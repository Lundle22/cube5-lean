import Cube5.CenterPushMainTable
import Cube5.CenterPushNormalTable
import Cube5.CenterPushNormal

namespace Cube5.Resume
open CenterTriangle CenterPush CenterPushN

def MainJobs (r : Rule) := Remaining (Library mainTable) r mainStart goal
def NormalJobs (r : Rule) := Remaining (Library normalTable) r normalStart base

theorem main_checked {r : Rule} (jobs : MainJobs r) : Main :=
  main_of (library_sound mainTable_ok) jobs

theorem normal_checked {r : Rule} (jobs : NormalJobs r)
    (extras : ∀ t ∈ triples, Done t) : Jobs :=
  normal (library_sound normalTable_ok) jobs extras

theorem center {r s : Rule} (major : MainJobs r) (minor : NormalJobs s)
    (extras : ∀ t ∈ triples, Done t) (anchor : Sharp.Anchor) (late : Sharp.Late) :
    CenterDefense :=
  CenterPushN.center (main_checked major) (normal_checked minor extras) anchor late

end Cube5.Resume
