import Cube5.TriBook

namespace Cube5.Mixed
open TriGrid

theorem reorder {m : Nat} (book : Book [124,93] [31,0,62,33] m) :
    Book [124,93] [33,31,0,62] m := by
  intro p q r bit
  obtain ⟨z,clear,fresh,safe⟩ := book p q r bit
  refine ⟨z,clear,?_,?_⟩
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or,and_assoc,and_comm,and_left_comm] using fresh
  rwa [show On [z,33,31,0,62] = On [z,31,0,62,33] by
    funext i; simp [On,or_assoc,or_left_comm,or_comm]]

end Cube5.Mixed
