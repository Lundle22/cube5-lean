import Cube5.SPushNextRemapPack000
import Cube5.SPushNextRemapPack001
import Cube5.SPushNextRemapPack002
import Cube5.SPushNextRemapPack003
import Cube5.SPushNextRemapPack004
import Cube5.SPushNextRemapPack005
import Cube5.SPushNextRemapPack006
import Cube5.SPushNextRemapPack007
import Cube5.SPushNextRemapPack008
import Cube5.SPushNextRemapPack009
import Cube5.SPushNextRemapPack010
import Cube5.SPushNextRemapPack011
import Cube5.SPushNextRemapPack012
import Cube5.SPushNextRemapPack013
import Cube5.SPushNextRemapPack014
import Cube5.SPushNextRemapPack015
import Cube5.SPushNextRemapPack016
import Cube5.SPushNextRemapPack017
import Cube5.SPushNextRemapPack018
import Cube5.SPushNextRemapPack019
import Cube5.SPushNextRemapPack020
import Cube5.SPushNextRemapPack021
import Cube5.SPushNextRemapPack022
import Cube5.SPushNextRemapPack023
import Cube5.SPushNextRemapPack024
import Cube5.SPushNextRemapPack025
import Cube5.SPushNextRemapPack026
import Cube5.SPushNextRemapPack027
import Cube5.SPushNextRemapPack028
import Cube5.SPushNextRemapPack029
import Cube5.SPushNextRemapPack030
import Cube5.SPushNextRemapPack031
import Cube5.SPushNextRemapPack032
import Cube5.SPushNextRemapPack033
import Cube5.SPushNextRemapPack034
import Cube5.SPushNextRemapPack035
import Cube5.SPushNextRemapPack036
import Cube5.SPushNextRemapPack037
import Cube5.SPushNextRemapPack038
import Cube5.SPushNextRemapPack039

namespace Cube5.SPushNext.RemapSet
open SPush

def recipes : List Recipe := (((((RemapPack000.recipes ++ RemapPack001.recipes) ++ (RemapPack002.recipes ++ (RemapPack003.recipes ++ RemapPack004.recipes))) ++ ((RemapPack005.recipes ++ RemapPack006.recipes) ++ (RemapPack007.recipes ++ (RemapPack008.recipes ++ RemapPack009.recipes)))) ++ (((RemapPack010.recipes ++ RemapPack011.recipes) ++ (RemapPack012.recipes ++ (RemapPack013.recipes ++ RemapPack014.recipes))) ++ ((RemapPack015.recipes ++ RemapPack016.recipes) ++ (RemapPack017.recipes ++ (RemapPack018.recipes ++ RemapPack019.recipes))))) ++ ((((RemapPack020.recipes ++ RemapPack021.recipes) ++ (RemapPack022.recipes ++ (RemapPack023.recipes ++ RemapPack024.recipes))) ++ ((RemapPack025.recipes ++ RemapPack026.recipes) ++ (RemapPack027.recipes ++ (RemapPack028.recipes ++ RemapPack029.recipes)))) ++ (((RemapPack030.recipes ++ RemapPack031.recipes) ++ (RemapPack032.recipes ++ (RemapPack033.recipes ++ RemapPack034.recipes))) ++ ((RemapPack035.recipes ++ RemapPack036.recipes) ++ (RemapPack037.recipes ++ (RemapPack038.recipes ++ RemapPack039.recipes))))))
theorem checked : Valid recipes := (SPush.append (SPush.append (SPush.append (SPush.append (SPush.append RemapPack000.checked RemapPack001.checked) (SPush.append RemapPack002.checked (SPush.append RemapPack003.checked RemapPack004.checked))) (SPush.append (SPush.append RemapPack005.checked RemapPack006.checked) (SPush.append RemapPack007.checked (SPush.append RemapPack008.checked RemapPack009.checked)))) (SPush.append (SPush.append (SPush.append RemapPack010.checked RemapPack011.checked) (SPush.append RemapPack012.checked (SPush.append RemapPack013.checked RemapPack014.checked))) (SPush.append (SPush.append RemapPack015.checked RemapPack016.checked) (SPush.append RemapPack017.checked (SPush.append RemapPack018.checked RemapPack019.checked))))) (SPush.append (SPush.append (SPush.append (SPush.append RemapPack020.checked RemapPack021.checked) (SPush.append RemapPack022.checked (SPush.append RemapPack023.checked RemapPack024.checked))) (SPush.append (SPush.append RemapPack025.checked RemapPack026.checked) (SPush.append RemapPack027.checked (SPush.append RemapPack028.checked RemapPack029.checked)))) (SPush.append (SPush.append (SPush.append RemapPack030.checked RemapPack031.checked) (SPush.append RemapPack032.checked (SPush.append RemapPack033.checked RemapPack034.checked))) (SPush.append (SPush.append RemapPack035.checked RemapPack036.checked) (SPush.append RemapPack037.checked (SPush.append RemapPack038.checked RemapPack039.checked))))))

end Cube5.SPushNext.RemapSet
