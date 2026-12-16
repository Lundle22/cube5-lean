import Cube5.QuadRows
import Cube5.QuadGroup0
import Cube5.QuadGroup1
import Cube5.QuadGroup2
import Cube5.QuadGroup3
import Cube5.QuadGroup4
import Cube5.QuadGroup5
import Cube5.QuadGroup6
import Cube5.QuadGroup7
import Cube5.QuadTarget0
import Cube5.QuadTarget1
import Cube5.QuadTarget2
import Cube5.QuadTarget3
import Cube5.QuadTarget4
import Cube5.QuadTarget5
import Cube5.QuadTarget6

namespace Cube5.QuadMask
def data := (List.append (List.append (List.append masks0 (List.append masks1 masks2)) (List.append (List.append masks3 masks4) (List.append masks5 masks6))) (List.append (List.append (List.append masks7 target0) (List.append target1 target2)) (List.append (List.append target3 target4) (List.append target5 target6))))
theorem valid : Catalog [31,62,104] [112,41,24,91,33,0] data :=
  (join (join (join checked0 (join checked1 checked2)) (join (join checked3 checked4) (join checked5 checked6))) (join (join (join checked7 chosen0) (join chosen1 chosen2)) (join (join chosen3 chosen4) (join chosen5 chosen6))))

end Cube5.QuadMask
#print axioms Cube5.QuadMask.valid
