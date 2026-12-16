import Cube5.SPushDPack000
import Cube5.SPushDPack001
import Cube5.SPushDPack002
import Cube5.SPushDPack003
import Cube5.SPushDPack004
import Cube5.SPushDPack005

namespace Cube5.SPush.DSet

def recipes : List Recipe := ((DPack000.recipes ++ (DPack001.recipes ++ DPack002.recipes)) ++ (DPack003.recipes ++ (DPack004.recipes ++ DPack005.recipes)))
theorem checked : Valid recipes := (SPush.append (SPush.append DPack000.checked (SPush.append DPack001.checked DPack002.checked)) (SPush.append DPack003.checked (SPush.append DPack004.checked DPack005.checked)))

end Cube5.SPush.DSet
