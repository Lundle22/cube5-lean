import Cube5.TemplatePart11

namespace Cube5.Pattern

def game384 : Targets := [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 6], [2, 5, 7], [3, 6, 7]]
set_option maxHeartbeats 5000000 in
theorem proof384 : Guarded game384 := Binary.certify game384 [
  ⟨0, 2, game74, [1, 5, 3, 6, 7, 4], proof74⟩,
  ⟨1, 2, game74, [0, 4, 3, 6, 7, 5], proof74⟩,
  ⟨2, 3, game29, [0, 1, 4, 6, 5, 7], proof29⟩,
  ⟨3, 2, game29, [0, 4, 1, 5, 6, 7], proof29⟩,
  ⟨4, 2, game74, [1, 5, 3, 6, 7, 0], proof74⟩,
  ⟨5, 2, game74, [0, 4, 3, 6, 7, 1], proof74⟩,
  ⟨6, 2, game74, [0, 4, 3, 1, 5, 7], proof74⟩,
  ⟨7, 2, game74, [0, 4, 3, 1, 5, 6], proof74⟩] (by decide +kernel)

end Cube5.Pattern
