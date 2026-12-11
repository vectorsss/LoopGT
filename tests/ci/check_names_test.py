"""Tests for the names that the checks of a pull request go by."""

import pathlib
import re
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[2]
# What a job's name ends with: nothing for a push or a pull request to the
# default branch, and the base branch for any other pull request.
_SUFFIX = ("${{ github.base_ref != '' && github.base_ref != "
           "github.event.repository.default_branch && "
           "format(' [base {0}]', github.base_ref) || '' }}")


class NamesTest(unittest.TestCase):
    """A run for another base cannot stand in for one against ``main``."""

    def test_every_job_of_a_required_workflow_names_its_base(self):
        found = 0
        for name in ('ci.yml', 'gate.yml'):
            text = (_ROOT / '.github/workflows' / name).read_text()
            names = re.findall(r'^    name: (.+)$', text, re.M)
            jobs = re.findall(r'^  \w+:\n(?:    #.*\n)*    name: ', text, re.M)
            self.assertEqual(len(names), len(jobs), name)
            for job in names:
                with self.subTest(workflow=name, job=job):
                    self.assertTrue(job.startswith('"'))
                    self.assertTrue(job.endswith(_SUFFIX + '"'), job)
                    found += 1
        self.assertEqual(found, 6)

    def test_every_job_first_compares_its_base_letter_by_letter(self):
        # GitHub's own comparison, in the name, does not tell "Main" from
        # "main".
        guard = (
            "        if: ${{ github.base_ref != '' && github.base_ref == "
            'github.event.repository.default_branch }}\n'
            '        env:\n'
            '          BASE_REF: ${{ github.base_ref }}\n'
            '          DEFAULT_BRANCH: '
            '${{ github.event.repository.default_branch }}\n'
            '        run: \'[[ "${BASE_REF}" == "${DEFAULT_BRANCH}" ]]\'\n')
        for name in ('ci.yml', 'gate.yml'):
            text = (_ROOT / '.github/workflows' / name).read_text()
            jobs = text.split('\n    steps:\n')[1:]
            self.assertEqual(len(jobs), {'ci.yml': 4, 'gate.yml': 2}[name])
            for job in jobs:
                first = job.split('\n      - ')[1]
                self.assertIn('The base branch is the one that', first)
                self.assertIn(guard, first + '\n')

    def test_the_checking_code_is_never_the_pull_requests_own(self):
        text = (_ROOT / '.github/actions/trusted-tools/action.yml').read_text()
        self.assertIn('if ! git cat-file -e "${base}:ci/__init__.py"', text)
        self.assertRegex(text, r'echo "::error::The base revision.*\n +exit 1')
        self.assertNotIn('::warning::', text)


if __name__ == '__main__':
    unittest.main()
