module

public import LoopGT.Domains.MaximinShare.Challenges.MmsThreeAgentsGoods

/-!
# Certificate of the challenge `mms_three_agents_goods`

A solution of the direction `lower` may give the data of an instance in place of a proof
(`docs/domain_packs.md`, "Certificates checked in Lean"). `python -m loopgt certificate-proof`
writes its proof from the data: `check_sound` applied to the data and to `by decide +kernel`, in
which the kernel evaluates `check`. A wrong `check` or `check_sound` proves no solution, so this
file needs no review, but `check_sound` must be proved from the three standard axioms.

## What a solver gives

For the value `c`, an upper bound `1 - c` on the quantity of the question, one instance with three
agents, its values natural numbers (scale rational values, agent by agent; a maximin share scales
with them), in which no allocation gives every agent `i` more than `(1 - c) * share i`:

* `items`: one object for each item. `value` is its value to the three agents, and `bundle` the
  number, `0`, `1` or `2`, of the bundle that holds it in the maximin partition of each agent;
* `share`: for each agent, a lower bound on her maximin share, at least `1`. Every bundle of her
  partition is worth at least that much to her;
* `need`: for each agent, the least natural number above `(1 - c) * share`, or a smaller one.

`check` then verifies that no allocation gives every agent her `need`. For example, the instance of
Feige, Sapir and Tauber, Section 2, with the values in the order of their matrix, has the shares
`40` and the needs `40`, and shows every gap below `1/40`:

    {"items": [{"value": {"first": 1, "second": 1, "third": 1},
                "bundle": {"first": 0, "second": 0, "third": 2}}, ...],
     "share": {"first": 40, "second": 40, "third": 40},
     "need": {"first": 40, "second": 40, "third": 40}}

## How fast it is

`search` goes through the allocations item by item, and drops a partial allocation once the needs
that are left exceed what the remaining items are worth, each to the agent who values it most. Two
things make it fast:

* the bound is sharp if the agents have nearly the same values and the same total, so scale them so
  that the three shares are about equal, and list the items from the most to the least valuable;
* `search` evaluates the needs that are left to numerals (`evaluated`), so two partial allocations
  with the same needs left are the same term, and the kernel, which remembers the terms that it has
  evaluated, searches it once. So the work grows with the number of different needs left, not with
  the number of allocations: 27 items with small values take seconds.
-/

@[expose] public section

namespace LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Certificate

/-- A natural number for each of the three agents. -/
structure Triple where
  /-- The number of the agent `0`. -/
  first : ℕ
  /-- The number of the agent `1`. -/
  second : ℕ
  /-- The number of the agent `2`. -/
  third : ℕ

/-- The number of the agent `i`. -/
def Triple.get (t : Triple) : Fin 3 → ℕ
  | 0 => t.first
  | 1 => t.second
  | 2 => t.third

/-- The largest of the three numbers. -/
def Triple.largest (t : Triple) : ℕ :=
  max (max t.first t.second) t.third

/-- An item. -/
structure Item where
  /-- Its value to each agent. -/
  value : Triple
  /-- The number, `0`, `1` or `2`, of the bundle that holds it in the partition of each agent. -/
  bundle : Triple

/-- The data of a certificate: an instance with three agents, a partition for each agent in three
bundles worth at least her `share`, and what each agent `need`s. -/
structure Data where
  /-- The items, with their values and their bundles. -/
  items : List Item
  /-- A positive lower bound on each agent's maximin share. -/
  share : Triple
  /-- For each agent, a natural number that is at most `(1 - c) * share + 1`: every natural number
  above `(1 - c) * share` is at least this. -/
  need : Triple

/-- The value to the agent `i` of the bundle `k` of her own partition. -/
def bundleSum (i : Fin 3) (k : ℕ) : List Item → ℕ
  | [] => 0
  | t :: ts => (if t.bundle.get i = k then t.value.get i else 0) + bundleSum i k ts

/-- What the items are worth, each to the agent who values it most. -/
def largestSum : List Item → ℕ
  | [] => 0
  | t :: ts => t.value.largest + largestSum ts

/-- `f n`. The case distinction makes the kernel evaluate `n` before it goes on with `f`. -/
def evaluated (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

/-- Whether some allocation of the items gives the three agents at least `x`, `y` and `z`. Here
`rest` is `largestSum` of the items, so that the answer is no if `x + y + z > rest`. -/
def search : List Item → (rest x y z : ℕ) → Bool
  | [], _, x, y, z => x + y + z == 0
  | t :: ts, rest, x, y, z =>
    Nat.ble (x + y + z) rest &&
      (evaluated (x - t.value.first) (fun x' => search ts (rest - t.value.largest) x' y z) ||
        evaluated (y - t.value.second) (fun y' => search ts (rest - t.value.largest) x y' z) ||
        evaluated (z - t.value.third) (fun z' => search ts (rest - t.value.largest) x y z'))

/-- Whether the numbers of the agent `i` are right: her `share` is positive, the three bundles of
her partition are worth at least that, so that it is at most her maximin share, and her `need` is at
most `(1 - c) * share + 1`. -/
def agentOk (c : Rat) (d : Data) (i : Fin 3) : Bool :=
  Nat.blt 0 (d.share.get i) &&
    Nat.ble (d.share.get i) (bundleSum i 0 d.items) &&
    Nat.ble (d.share.get i) (bundleSum i 1 d.items) &&
    Nat.ble (d.share.get i) (bundleSum i 2 d.items) &&
    decide ((d.need.get i : Rat) ≤ (1 - c) * (d.share.get i : Rat) + 1)

/-- Whether `d` is an instance that has no `r`-MMS allocation for any `r > 1 - c`, and `c` is above
`lowerBaseline`. -/
def check (c : Rat) (d : Data) : Bool :=
  decide (1 / 40 < c) && decide (c ≤ 1) &&
    agentOk c d 0 && agentOk c d 1 && agentOk c d 2 &&
    !search d.items (largestSum d.items) d.need.first d.need.second d.need.third

/-- What `check` accepts solves the direction. The instance has the items of `d`, with their values
as real numbers. Let `b < c`, and suppose that it has a `(1 - b)`-MMS allocation. The partition of
the agent `i` shows that her maximin share is at least `share i > 0`, and `1 - b > 1 - c ≥ 0`, so
her bundle is worth more than `(1 - c) * share i`, hence at least `need i`, as both are natural
numbers. But `search` finds no allocation that gives every agent her `need`. -/
theorem check_sound (c : Rat) (d : Data) (h : check c d = true) :
    lower c := by
  sorry

end LoopGT.MaximinShare.Challenges.MmsThreeAgentsGoods.Certificate
