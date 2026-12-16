import Cube5.SPushHPack000
import Cube5.SPushHPack001
import Cube5.SPushHPack002
import Cube5.SPushHPack003
import Cube5.SPushHPack004
import Cube5.SPushHPack005
import Cube5.SPushHPack006
import Cube5.SPushHPack007
import Cube5.SPushHPack008
import Cube5.SPushHPack009
import Cube5.SPushHPack010
import Cube5.SPushHPack011
import Cube5.SPushHPack012
import Cube5.SPushHPack013
import Cube5.SPushHPack014
import Cube5.SPushHPack015
import Cube5.SPushHPack016
import Cube5.SPushHPack017
import Cube5.SPushHPack018
import Cube5.SPushHPack019
import Cube5.SPushHPack020
import Cube5.SPushHPack021
import Cube5.SPushHPack022
import Cube5.SPushHPack023
import Cube5.SPushHPack024
import Cube5.SPushHPack025
import Cube5.SPushHPack026
import Cube5.SPushHPack027
import Cube5.SPushHPack028
import Cube5.SPushHPack029
import Cube5.SPushHPack030
import Cube5.SPushHPack031
import Cube5.SPushHPack032
import Cube5.SPushHPack033

namespace Cube5.SPush.HSet

def recipes : List Recipe := (((((HPack000.recipes ++ HPack001.recipes) ++ (HPack002.recipes ++ HPack003.recipes)) ++ ((HPack004.recipes ++ HPack005.recipes) ++ (HPack006.recipes ++ HPack007.recipes))) ++ (((HPack008.recipes ++ HPack009.recipes) ++ (HPack010.recipes ++ HPack011.recipes)) ++ ((HPack012.recipes ++ HPack013.recipes) ++ (HPack014.recipes ++ (HPack015.recipes ++ HPack016.recipes))))) ++ ((((HPack017.recipes ++ HPack018.recipes) ++ (HPack019.recipes ++ HPack020.recipes)) ++ ((HPack021.recipes ++ HPack022.recipes) ++ (HPack023.recipes ++ HPack024.recipes))) ++ (((HPack025.recipes ++ HPack026.recipes) ++ (HPack027.recipes ++ HPack028.recipes)) ++ ((HPack029.recipes ++ HPack030.recipes) ++ (HPack031.recipes ++ (HPack032.recipes ++ HPack033.recipes))))))
theorem checked : Valid recipes := (SPush.append (SPush.append (SPush.append (SPush.append (SPush.append HPack000.checked HPack001.checked) (SPush.append HPack002.checked HPack003.checked)) (SPush.append (SPush.append HPack004.checked HPack005.checked) (SPush.append HPack006.checked HPack007.checked))) (SPush.append (SPush.append (SPush.append HPack008.checked HPack009.checked) (SPush.append HPack010.checked HPack011.checked)) (SPush.append (SPush.append HPack012.checked HPack013.checked) (SPush.append HPack014.checked (SPush.append HPack015.checked HPack016.checked))))) (SPush.append (SPush.append (SPush.append (SPush.append HPack017.checked HPack018.checked) (SPush.append HPack019.checked HPack020.checked)) (SPush.append (SPush.append HPack021.checked HPack022.checked) (SPush.append HPack023.checked HPack024.checked))) (SPush.append (SPush.append (SPush.append HPack025.checked HPack026.checked) (SPush.append HPack027.checked HPack028.checked)) (SPush.append (SPush.append HPack029.checked HPack030.checked) (SPush.append HPack031.checked (SPush.append HPack032.checked HPack033.checked))))))

end Cube5.SPush.HSet
