import Cube5.SPushNextLPack000
import Cube5.SPushNextLPack001
import Cube5.SPushNextLPack002
import Cube5.SPushNextLPack003
import Cube5.SPushNextLPack004
import Cube5.SPushNextLPack005
import Cube5.SPushNextLPack006
import Cube5.SPushNextLPack007
import Cube5.SPushNextLPack008
import Cube5.SPushNextLPack009
import Cube5.SPushNextLPack010
import Cube5.SPushNextLPack011
import Cube5.SPushNextLPack012
import Cube5.SPushNextLPack013
import Cube5.SPushNextLPack014
import Cube5.SPushNextLPack015
import Cube5.SPushNextLPack016
import Cube5.SPushNextLPack017
import Cube5.SPushNextLPack018
import Cube5.SPushNextLPack019
import Cube5.SPushNextLPack020
import Cube5.SPushNextLPack021
import Cube5.SPushNextLPack022
import Cube5.SPushNextLPack023
import Cube5.SPushNextLPack024
import Cube5.SPushNextLPack025
import Cube5.SPushNextLPack026
import Cube5.SPushNextLPack027
import Cube5.SPushNextLPack028
import Cube5.SPushNextLPack029
import Cube5.SPushNextLPack030
import Cube5.SPushNextLPack031
import Cube5.SPushNextLPack032
import Cube5.SPushNextLPack033
import Cube5.SPushNextLPack034
import Cube5.SPushNextLPack035
import Cube5.SPushNextLPack036
import Cube5.SPushNextLPack037
import Cube5.SPushNextLPack038
import Cube5.SPushNextLPack039

namespace Cube5.SPushNext.LSet
open SPush

def recipes : List Recipe := (((((LPack000.recipes ++ LPack001.recipes) ++ (LPack002.recipes ++ (LPack003.recipes ++ LPack004.recipes))) ++ ((LPack005.recipes ++ LPack006.recipes) ++ (LPack007.recipes ++ (LPack008.recipes ++ LPack009.recipes)))) ++ (((LPack010.recipes ++ LPack011.recipes) ++ (LPack012.recipes ++ (LPack013.recipes ++ LPack014.recipes))) ++ ((LPack015.recipes ++ LPack016.recipes) ++ (LPack017.recipes ++ (LPack018.recipes ++ LPack019.recipes))))) ++ ((((LPack020.recipes ++ LPack021.recipes) ++ (LPack022.recipes ++ (LPack023.recipes ++ LPack024.recipes))) ++ ((LPack025.recipes ++ LPack026.recipes) ++ (LPack027.recipes ++ (LPack028.recipes ++ LPack029.recipes)))) ++ (((LPack030.recipes ++ LPack031.recipes) ++ (LPack032.recipes ++ (LPack033.recipes ++ LPack034.recipes))) ++ ((LPack035.recipes ++ LPack036.recipes) ++ (LPack037.recipes ++ (LPack038.recipes ++ LPack039.recipes))))))
theorem checked : Valid recipes := (SPush.append (SPush.append (SPush.append (SPush.append (SPush.append LPack000.checked LPack001.checked) (SPush.append LPack002.checked (SPush.append LPack003.checked LPack004.checked))) (SPush.append (SPush.append LPack005.checked LPack006.checked) (SPush.append LPack007.checked (SPush.append LPack008.checked LPack009.checked)))) (SPush.append (SPush.append (SPush.append LPack010.checked LPack011.checked) (SPush.append LPack012.checked (SPush.append LPack013.checked LPack014.checked))) (SPush.append (SPush.append LPack015.checked LPack016.checked) (SPush.append LPack017.checked (SPush.append LPack018.checked LPack019.checked))))) (SPush.append (SPush.append (SPush.append (SPush.append LPack020.checked LPack021.checked) (SPush.append LPack022.checked (SPush.append LPack023.checked LPack024.checked))) (SPush.append (SPush.append LPack025.checked LPack026.checked) (SPush.append LPack027.checked (SPush.append LPack028.checked LPack029.checked)))) (SPush.append (SPush.append (SPush.append LPack030.checked LPack031.checked) (SPush.append LPack032.checked (SPush.append LPack033.checked LPack034.checked))) (SPush.append (SPush.append LPack035.checked LPack036.checked) (SPush.append LPack037.checked (SPush.append LPack038.checked LPack039.checked))))))

end Cube5.SPushNext.LSet
