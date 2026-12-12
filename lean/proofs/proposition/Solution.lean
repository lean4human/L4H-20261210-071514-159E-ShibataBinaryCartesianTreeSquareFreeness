-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Cartesian.SquareFreeCode

private def toUpstreamShape : ShibataCartesian.Shape → CartesianCode.Shape
  | .empty => .empty
  | .fork left right => .fork (toUpstreamShape left) (toUpstreamShape right)

private theorem replicate_idxOf_false (n : Nat) :
    (List.replicate n true).idxOf false = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.idxOf_cons, ih]

private theorem rightPath_eq (n : Nat) :
    toUpstreamShape (ShibataCartesian.rightPath n) =
      CartesianCode.shape (List.replicate n true) := by
  rw [CartesianCode.shape]
  simp only [replicate_idxOf_false, List.length_replicate, Nat.lt_irrefl, if_false]
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (CartesianCode.Shape.fork .empty) ih

private theorem shape_eq (word : List Bool) :
    toUpstreamShape (ShibataCartesian.shape word) = CartesianCode.shape word := by
  have leftPath := rightPath_eq (word.idxOf false)
  have allOnesPath := rightPath_eq word.length
  rw [CartesianCode.shape] at leftPath allOnesPath
  simp only [replicate_idxOf_false, List.length_replicate, Nat.lt_irrefl, if_false]
    at leftPath allOnesPath
  rw [ShibataCartesian.shape, CartesianCode.shape]
  by_cases hasZero : word.idxOf false < word.length
  · simp only [if_pos hasZero, toUpstreamShape, leftPath,
      shape_eq (word.drop (word.idxOf false + 1))]
  · simp only [if_neg hasZero, allOnesPath]
termination_by word.length
decreasing_by simp [List.length_drop]; omega

private theorem window_eq (word : Nat → Bool) (i h : Nat) :
    toUpstreamShape (ShibataCartesian.window word i h) = CartesianCode.window word i h :=
  shape_eq (List.ofFn (fun j : Fin h => word (i + j.val)))

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨word, avoids⟩ := CartesianCode.shibata_binary_witness
  refine ⟨word, ?_⟩
  intro i h bound sameShape
  apply avoids i h bound
  simpa only [window_eq] using congrArg toUpstreamShape sameShape
