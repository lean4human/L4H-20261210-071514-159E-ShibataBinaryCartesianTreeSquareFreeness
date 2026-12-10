import Mathlib

/-!
Shibata, Mieno, Köppl and Inenaga, arXiv:2607.00674v2.
Tables 1 and 2, Cartesian-Tree Equivalence, alphabet size 2 and threshold 4.
-/

/-- Ordered binary-tree shapes with no vertex labels. -/
inductive ShibataCartesian.Shape where
  | empty
  | fork (left right : ShibataCartesian.Shape)

def ShibataCartesian.rightPath : Nat → ShibataCartesian.Shape
  | 0 => .empty
  | n + 1 => .fork .empty (ShibataCartesian.rightPath n)

/-- Binary Cartesian tree with the leftmost minimum as root and false below true.
The ones before the first zero form a right path. An all-one list also forms a right path. -/
def ShibataCartesian.shape (word : List Bool) : ShibataCartesian.Shape :=
  let root := word.idxOf false
  if root < word.length then
    .fork (ShibataCartesian.rightPath root)
      (ShibataCartesian.shape (word.drop (root + 1)))
  else
    ShibataCartesian.rightPath word.length
termination_by word.length
decreasing_by simp [List.length_drop]; omega

/-- The shape of the factor of length h starting at position i. -/
def ShibataCartesian.window (word : Nat → Bool) (i h : Nat) : ShibataCartesian.Shape :=
  ShibataCartesian.shape (List.ofFn (fun j : Fin h => word (i + j.val)))

def wishpool_target_prop : Prop :=
  ∃ word : Nat → Bool, ∀ i h : Nat, 4 ≤ h →
    ShibataCartesian.window word i h ≠ ShibataCartesian.window word (i + h) h
