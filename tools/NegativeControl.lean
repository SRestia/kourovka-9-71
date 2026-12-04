import Fomin971

/-! Negative control: the conditional statement must NOT be accepted as the answer.
This file is expected to FAIL to compile (type mismatch). -/

example : ¬ Fomin971.OriginalQuestion.{0, 0} :=
  fun _ => Fomin971.G_twoTransitive
