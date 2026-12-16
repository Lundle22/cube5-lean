import Cube5.SPushNextShiftPack000
import Cube5.SPushNextShiftPack001
import Cube5.SPushNextShiftPack002
import Cube5.SPushNextShiftPack003
import Cube5.SPushNextShiftPack004
import Cube5.SPushNextShiftPack005
import Cube5.SPushNextShiftPack006
import Cube5.SPushNextShiftPack007
import Cube5.SPushNextShiftPack008
import Cube5.SPushNextShiftPack009
import Cube5.SPushNextShiftPack010
import Cube5.SPushNextShiftPack011
import Cube5.SPushNextShiftPack012
import Cube5.SPushNextShiftPack013
import Cube5.SPushNextShiftPack014
import Cube5.SPushNextShiftPack015
import Cube5.SPushNextShiftPack016
import Cube5.SPushNextShiftPack017
import Cube5.SPushNextShiftPack018
import Cube5.SPushNextShiftPack019
import Cube5.SPushNextShiftPack020
import Cube5.SPushNextShiftPack021
import Cube5.SPushNextShiftPack022
import Cube5.SPushNextShiftPack023
import Cube5.SPushNextShiftPack024
import Cube5.SPushNextShiftPack025
import Cube5.SPushNextShiftPack026
import Cube5.SPushNextShiftPack027
import Cube5.SPushNextShiftPack028
import Cube5.SPushNextShiftPack029
import Cube5.SPushNextShiftPack030
import Cube5.SPushNextShiftPack031
import Cube5.SPushNextShiftPack032
import Cube5.SPushNextShiftPack033
import Cube5.SPushNextShiftPack034
import Cube5.SPushNextShiftPack035
import Cube5.SPushNextShiftPack036
import Cube5.SPushNextShiftPack037
import Cube5.SPushNextShiftPack038
import Cube5.SPushNextShiftPack039
import Cube5.SPushNextShiftPack040
import Cube5.SPushNextShiftPack041
import Cube5.SPushNextShiftPack042
import Cube5.SPushNextShiftPack043
import Cube5.SPushNextShiftPack044
import Cube5.SPushNextShiftPack045
import Cube5.SPushNextShiftPack046
import Cube5.SPushNextShiftPack047
import Cube5.SPushNextShiftPack048
import Cube5.SPushNextShiftPack049

namespace Cube5.SPushNext.ShiftSet
open SPush

def recipes : List Recipe := (((((ShiftPack000.recipes ++ (ShiftPack001.recipes ++ ShiftPack002.recipes)) ++ (ShiftPack003.recipes ++ (ShiftPack004.recipes ++ ShiftPack005.recipes))) ++ ((ShiftPack006.recipes ++ (ShiftPack007.recipes ++ ShiftPack008.recipes)) ++ (ShiftPack009.recipes ++ (ShiftPack010.recipes ++ ShiftPack011.recipes)))) ++ (((ShiftPack012.recipes ++ (ShiftPack013.recipes ++ ShiftPack014.recipes)) ++ (ShiftPack015.recipes ++ (ShiftPack016.recipes ++ ShiftPack017.recipes))) ++ ((ShiftPack018.recipes ++ (ShiftPack019.recipes ++ ShiftPack020.recipes)) ++ ((ShiftPack021.recipes ++ ShiftPack022.recipes) ++ (ShiftPack023.recipes ++ ShiftPack024.recipes))))) ++ ((((ShiftPack025.recipes ++ (ShiftPack026.recipes ++ ShiftPack027.recipes)) ++ (ShiftPack028.recipes ++ (ShiftPack029.recipes ++ ShiftPack030.recipes))) ++ ((ShiftPack031.recipes ++ (ShiftPack032.recipes ++ ShiftPack033.recipes)) ++ (ShiftPack034.recipes ++ (ShiftPack035.recipes ++ ShiftPack036.recipes)))) ++ (((ShiftPack037.recipes ++ (ShiftPack038.recipes ++ ShiftPack039.recipes)) ++ (ShiftPack040.recipes ++ (ShiftPack041.recipes ++ ShiftPack042.recipes))) ++ ((ShiftPack043.recipes ++ (ShiftPack044.recipes ++ ShiftPack045.recipes)) ++ ((ShiftPack046.recipes ++ ShiftPack047.recipes) ++ (ShiftPack048.recipes ++ ShiftPack049.recipes))))))
theorem checked : Valid recipes := (SPush.append (SPush.append (SPush.append (SPush.append (SPush.append ShiftPack000.checked (SPush.append ShiftPack001.checked ShiftPack002.checked)) (SPush.append ShiftPack003.checked (SPush.append ShiftPack004.checked ShiftPack005.checked))) (SPush.append (SPush.append ShiftPack006.checked (SPush.append ShiftPack007.checked ShiftPack008.checked)) (SPush.append ShiftPack009.checked (SPush.append ShiftPack010.checked ShiftPack011.checked)))) (SPush.append (SPush.append (SPush.append ShiftPack012.checked (SPush.append ShiftPack013.checked ShiftPack014.checked)) (SPush.append ShiftPack015.checked (SPush.append ShiftPack016.checked ShiftPack017.checked))) (SPush.append (SPush.append ShiftPack018.checked (SPush.append ShiftPack019.checked ShiftPack020.checked)) (SPush.append (SPush.append ShiftPack021.checked ShiftPack022.checked) (SPush.append ShiftPack023.checked ShiftPack024.checked))))) (SPush.append (SPush.append (SPush.append (SPush.append ShiftPack025.checked (SPush.append ShiftPack026.checked ShiftPack027.checked)) (SPush.append ShiftPack028.checked (SPush.append ShiftPack029.checked ShiftPack030.checked))) (SPush.append (SPush.append ShiftPack031.checked (SPush.append ShiftPack032.checked ShiftPack033.checked)) (SPush.append ShiftPack034.checked (SPush.append ShiftPack035.checked ShiftPack036.checked)))) (SPush.append (SPush.append (SPush.append ShiftPack037.checked (SPush.append ShiftPack038.checked ShiftPack039.checked)) (SPush.append ShiftPack040.checked (SPush.append ShiftPack041.checked ShiftPack042.checked))) (SPush.append (SPush.append ShiftPack043.checked (SPush.append ShiftPack044.checked ShiftPack045.checked)) (SPush.append (SPush.append ShiftPack046.checked ShiftPack047.checked) (SPush.append ShiftPack048.checked ShiftPack049.checked))))))

end Cube5.SPushNext.ShiftSet
