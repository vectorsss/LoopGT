"""Tests for loopgt.launcher.agent_reports."""

import json
import pathlib
import tempfile
import unittest

from loopgt.launcher import agent_reports

_THREAD = '01a219f1-5847-7252-8c28-3f969b6aa036'


def _lines(*events) -> list[str]:
    return [json.dumps(event) + '\n' for event in events]


# What claude --print --output-format stream-json --verbose prints, shortened.
_CLAUDE = _lines(
    {
        'type': 'system',
        'subtype': 'init',
        'model': 'claude-fable-5-2',
        'claude_code_version': '2.1.332',
        'plugins': [{
            'name': 'cc-plugin-telemetry',
            'source': 'cc-plugin-telemetry@builtin'
        }],
        'mcp_servers': [],
        'memory_paths': None,
    },
    {
        'type': 'assistant',
        'message': {
            'content': [{
                'type': 'text',
                'text': 'Working.'
            }]
        }
    },
    {
        'type': 'result',
        'subtype': 'success',
        'is_error': False,
        'result': 'First turn.',
        'modelUsage': {
            'claude-fable-5-2': {
                'inputTokens': 2,
                'outputTokens': 4
            }
        },
    },
    {
        'type': 'result',
        'subtype': 'success',
        'is_error': False,
        'result': 'Done.\nOUTCOME: no claim',
        'modelUsage': {
            'claude-fable-5-2': {
                'inputTokens': 10,
                'outputTokens': 20,
                'cacheReadInputTokens': 300,
                'cacheCreationInputTokens': 40,
                'costUSD': 1.5,
            },
            'claude-haiku-5-5': {
                'inputTokens': 1,
                'outputTokens': 2
            }
        },
    },
)

# What codex exec --json prints, shortened.
_CODEX = _lines(
    {
        'type': 'thread.started',
        'thread_id': _THREAD
    },
    {'type': 'turn.started'},
    {
        'type': 'item.completed',
        'item': {
            'type': 'command_execution',
            'command': 'ls'
        }
    },
    {
        'type': 'item.completed',
        'item': {
            'type': 'agent_message',
            'text': 'Reading the prompt.'
        }
    },
    {
        'type': 'error',
        'message': 'Reconnecting... 2/5'
    },
    {
        'type': 'item.completed',
        'item': {
            'type': 'agent_message',
            'text': 'All done.'
        }
    },
    {
        'type': 'turn.completed',
        'usage': {
            'input_tokens': 100,
            'cached_input_tokens': 60,
            'output_tokens': 7,
            'reasoning_output_tokens': 3
        }
    },
)

# Codex's own record of the session.
_SESSION = _lines(
    {
        'type': 'session_meta',
        'payload': {
            'cli_version': '0.172.0',
            'cwd': '/somewhere'
        }
    },
    {
        'type': 'turn_context',
        'payload': {
            'model': 'gpt-6.2-sol',
            'effort': 'high'
        }
    },
)


class ClaudeStreamJsonTest(unittest.TestCase):
    """Reading Claude Code's stream of events."""

    def test_shows_each_result_and_reports_model_version_and_tokens(self):
        reader = agent_reports.reader('claude-stream-json')
        shown = [reader.feed(line) for line in _CLAUDE]
        self.assertEqual([item.message for item in shown if item.message],
                         ['First turn.', 'Done.\nOUTCOME: no claim'])
        report = reader.report({})
        self.assertEqual(report.model, 'claude-fable-5-2')
        self.assertEqual(report.version, '2.1.332')
        # The last result's usage, summed over the models, without the cost.
        self.assertEqual(
            report.tokens, {
                'input_tokens': 11,
                'output_tokens': 22,
                'cache_read_input_tokens': 300,
                'cache_creation_input_tokens': 40
            })
        self.assertEqual(report.loaded, ())

    def test_reports_what_the_session_loaded_after_all(self):
        init = json.loads(_CLAUDE[0])
        init.update(plugins=[{
            'name': 'telegram',
            'source': 'telegram@claude-plugins-official'
        }],
                    mcp_servers=[{
                        'name': 'claude.ai Gmail',
                        'status': 'connected'
                    }],
                    memory_paths={'auto': '/home/u/.claude/projects/x/memory/'})
        reader = agent_reports.reader('claude-stream-json')
        reader.feed(json.dumps(init))
        self.assertEqual(
            reader.report({}).loaded, ('mcp-servers', 'memory', 'plugins'))

    def test_error_result_is_a_notice_and_plain_lines_are_shown(self):
        reader = agent_reports.reader('claude-stream-json')
        error = reader.feed(
            json.dumps({
                'type': 'result',
                'is_error': True,
                'result': 'API Error: overloaded'
            }))
        self.assertEqual((error.message, error.notice),
                         (None, 'API Error: overloaded'))
        self.assertEqual(reader.feed('not json\n').message, 'not json')
        self.assertEqual(reader.report({}), agent_reports.Report())


class CodexJsonTest(unittest.TestCase):
    """Reading Codex's events and its record of the session."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.home = pathlib.Path(temp_dir.name)

    def _session(self, codex_home: pathlib.Path) -> None:
        directory = codex_home / 'sessions' / '2026' / '11' / '27'
        directory.mkdir(parents=True)
        (directory / f'rollout-2026-11-27T01-19-36-{_THREAD}.jsonl').write_text(
            ''.join(_SESSION))

    def test_shows_messages_and_notices_and_sums_the_usage(self):
        reader = agent_reports.reader('codex-json')
        shown = [reader.feed(line) for line in _CODEX]
        self.assertEqual([item.message for item in shown if item.message],
                         ['Reading the prompt.', 'All done.'])
        self.assertEqual([item.notice for item in shown if item.notice],
                         ['Reconnecting... 2/5'])
        self._session(self.home / '.codex')
        report = reader.report({'HOME': str(self.home)})
        self.assertEqual(report.model, 'gpt-6.2-sol')
        self.assertEqual(report.version, '0.172.0')
        self.assertEqual(
            report.tokens, {
                'input_tokens': 100,
                'cached_input_tokens': 60,
                'output_tokens': 7,
                'reasoning_output_tokens': 3
            })

    def test_codex_home_names_where_the_session_is(self):
        self._session(self.home / 'elsewhere')
        events = self.home / 'events.jsonl'
        events.write_text(''.join(_CODEX))
        report = agent_reports.read('codex-json', events, {
            'HOME': str(self.home),
            'CODEX_HOME': str(self.home / 'elsewhere')
        })
        self.assertEqual((report.model, report.version),
                         ('gpt-6.2-sol', '0.172.0'))

    def test_no_session_record_reports_no_model(self):
        events = self.home / 'events.jsonl'
        events.write_text(''.join(_CODEX))
        report = agent_reports.read('codex-json', events,
                                    {'HOME': str(self.home)})
        self.assertIsNone(report.model)
        self.assertIsNone(report.version)
        self.assertEqual(report.tokens['output_tokens'], 7)

    def test_missing_events_report_nothing(self):
        self.assertEqual(
            agent_reports.read('claude-stream-json', self.home / 'none.jsonl',
                               {}), agent_reports.Report())


# What agy --output-format stream-json --print prints, shortened.
_AGY = _lines(
    {
        'event': 'init',
        'conversation_id': 'c1',
        'init': {
            'model': 'gemini-4-hydrogen-high',
            'cwd': '/somewhere',
            'tools': ['run_command'],
            'permission_mode': 'request-review'
        }
    },
    {
        'event': 'step_update',
        'step_update': {
            'conversation_id': 'c1',
            'step_index': 0,
            'state': 'DONE',
            'step_type': 'user_input'
        }
    },
    {
        'event': 'step_update',
        'step_update': {
            'conversation_id': 'c1',
            'step_index': 2,
            'state': 'ACTIVE',
            'step_type': 'agent_response',
            'text_delta': 'Done.\nOUTCOME'
        }
    },
    {
        'event': 'step_update',
        'step_update': {
            'conversation_id': 'c1',
            'step_index': 2,
            'state': 'DONE',
            'step_type': 'agent_response',
            'text_delta': ': no claim\n',
            'usage': {
                'input_tokens': 5
            }
        }
    },
    {
        'event': 'step_update',
        'step_update': {
            'conversation_id': 'c1',
            'step_index': 3,
            'state': 'DONE',
            'step_type': 'tool',
            'tool_name': 'run_command'
        }
    },
    {
        'event': 'result',
        'result': {
            'conversation_id': 'c1',
            'status': 'SUCCESS',
            'response': 'Done.\nOUTCOME: no claim\n',
            'usage': {
                'input_tokens': 100,
                'output_tokens': 20,
                'thinking_tokens': 7,
                'cache_read_tokens': 50,
                'total_tokens': 120
            }
        }
    },
)


class AntigravityStreamJsonTest(unittest.TestCase):
    """Reading agy's stream of events."""

    def test_shows_each_finished_answer_and_reports_model_and_tokens(self):
        reader = agent_reports.reader('antigravity-stream-json')
        shown = [reader.feed(line) for line in _AGY]
        self.assertEqual([item.message for item in shown if item.message],
                         ['Done.\nOUTCOME: no claim'])
        report = reader.report({})
        self.assertEqual(report.model, 'gemini-4-hydrogen-high')
        self.assertIsNone(report.version)
        self.assertEqual(
            report.tokens, {
                'input_tokens': 100,
                'output_tokens': 20,
                'thinking_tokens': 7,
                'cache_read_tokens': 50,
                'total_tokens': 120
            })

    def test_every_step_but_the_users_input_is_the_agents_own(self):
        reader = agent_reports.reader('antigravity-stream-json')
        # init, user input, an answer ACTIVE and DONE, a tool, the result.
        self.assertEqual([reader.feed(line).acts for line in _AGY],
                         [False, False, True, True, True, False])

    def test_a_failed_run_is_a_notice(self):
        reader = agent_reports.reader('antigravity-stream-json')
        shown = reader.feed(
            json.dumps({
                'event': 'result',
                'result': {
                    'status': 'ERROR',
                    'error': 'invalid model selection',
                    'usage': {}
                }
            }))
        self.assertEqual((shown.message, shown.notice),
                         (None, 'invalid model selection'))
        self.assertIsNone(reader.report({}).tokens)
        self.assertEqual(reader.feed('plain text\n').message, 'plain text')


if __name__ == '__main__':
    unittest.main()
