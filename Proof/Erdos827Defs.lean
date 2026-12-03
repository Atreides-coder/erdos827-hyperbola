module

public import Mathlib

@[expose] public section

namespace E827

/-- Four times the squared circumradius on the rectangular hyperbola, expressed
in the squared parameters of its three points. -/
noncomputable def score (x y z : ℝ) : ℝ :=
  (1 + x * y) * (1 + x * z) * (1 + y * z) / (x * y * z)

end E827
