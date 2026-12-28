import EthVRF.Spec.LeanVrf

/-!
Checks the vectors of `crates/xmss/tests/vectors/vrf.txt` with the specification of leanVRF in Lean:
`make vrf-vectors`. `../vrf-vectors/` writes them, with leanVM, and checks them with the official
specification.
-/

open LeanVrf

def unhex (s : String) : Except String Bytes :=
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 87)
    else .error s
  let rec go : List Char → Except String Bytes
    | [] => .ok []
    | [_] => .error s
    | a :: b :: rest => do return UInt8.ofNat (16 * (← digit a) + (← digit b)) :: (← go rest)
  go s.toList

/-- The slots of `first..=last` below node `index` of level `level`. -/
def slotsBelow (first last level index : Nat) : Nat :=
  min (last + 1) ((index + 1) * 2 ^ level) - max first (index * 2 ^ level)

/-- The specification draws 1,024 secrets for each slot: a node above more slots takes too long. -/
def maxSlots : Nat := 100

/-- Whether a line agrees, and what it checked. -/
def check (line : String) : Except String (List String) := do
  let fail {α : Type} : Except String α := .error line
  match line.splitOn " " with
  | ["key", seed, first, last, root, _] =>
    let some first := first.toNat? | fail
    let some last := last.toNat? | fail
    if last - first ≥ maxSlots then return ["larger key, not checked"]
    if publicKeyBytes (← unhex seed) first last != (← unhex root) then fail
    return ["key"]
  | ["proof", seed, first, last, slot, proof] =>
    let some first := first.toNat? | fail
    let some last := last.toNat? | fail
    let some slot := slot.toNat? | fail
    let (seed, proof) := (← unhex seed, ← unhex proof)
    if last - first < maxSlots then
      if proveBytes seed first last slot != proof then fail
      return ["proof"]
    if proof.length != proofBytes || secret seed slot != proof.take valueBytes then fail
    let mut checked := ["secret"]
    for level in [0:treeDepth] do
      let index := (slot >>> level) ^^^ 1
      if slotsBelow first last level index ≤ maxSlots then
        if treeNode seed first last level index !=
            (proof.drop (valueBytes * (level + 1))).take valueBytes then fail
        checked := "sibling" :: checked
    return checked
  | ["verify", root, slot, proof, valid] =>
    let some slot := slot.toNat? | fail
    if toString (verifyBytes (← unhex root) slot.toUInt64 (← unhex proof)) != valid then fail
    return ["verify"]
  | _ => fail

def main : IO UInt32 := do
  let mut checked := []
  let lines := (← (← IO.getStdin).readToEnd).trimAscii.copy.splitOn "\n"
  for task in lines.map fun line ↦ Task.spawn fun _ ↦ check line do
    match task.get with
    | .ok done => checked := done ++ checked
    | .error line => IO.eprintln s!"the specification disagrees: {line}"; return 1
  -- A line lost must not go unnoticed. `check.py` checks the larger keys and all their siblings.
  let expected := [("key", 8), ("larger key, not checked", 5), ("proof", 17), ("secret", 20),
    ("sibling", 567), ("verify", 99)]
  let count := expected.map fun (kind, _) ↦ (kind, checked.count kind)
  IO.println s!"the specification agrees: {count}"
  return if count = expected then 0 else 1
