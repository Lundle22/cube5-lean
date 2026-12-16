import Cube5.SPushFixPlusPack000
import Cube5.SPushFixPlusPack001
import Cube5.SPushFixPlusPack002
import Cube5.SPushFixPlusPack003
import Cube5.SPushFixPlusPack004
import Cube5.SPushFixPlusPack005
import Cube5.SPushFixPlusPack006
import Cube5.SPushFixPlusPack007
import Cube5.SPushFixPlusPack008
import Cube5.SPushFixPlusPack009
import Cube5.SPushFixPlusPack010
import Cube5.SPushFixPlusPack011
import Cube5.SPushFixPlusPack012
import Cube5.SPushFixPlusPack013
import Cube5.SPushFixPlusPack014
import Cube5.SPushFixPlusPack015
import Cube5.SPushFixPlusPack016
import Cube5.SPushFixPlusPack017
import Cube5.SPushFixPlusPack018
import Cube5.SPushFixPlusPack019
import Cube5.SPushFixPlusPack020
import Cube5.SPushFixPlusPack021
import Cube5.SPushFixPlusPack022
import Cube5.SPushFixPlusPack023
import Cube5.SPushFixPlusPack024
import Cube5.SPushFixPlusPack025
import Cube5.SPushFixPlusPack026
import Cube5.SPushFixPlusPack027
import Cube5.SPushFixPlusPack028
import Cube5.SPushFixPlusPack029
import Cube5.SPushFixPlusPack030
import Cube5.SPushFixPlusPack031
import Cube5.SPushFixPlusPack032
import Cube5.SPushFixPlusPack033
import Cube5.SPushFixPlusPack034
import Cube5.SPushFixPlusPack035
import Cube5.SPushFixPlusPack036
import Cube5.SPushFixPlusPack037
import Cube5.SPushFixPlusPack038
import Cube5.SPushFixPlusPack039
import Cube5.SPushFixPlusPack040
import Cube5.SPushFixPlusPack041
import Cube5.SPushFixPlusPack042
import Cube5.SPushFixPlusPack043
import Cube5.SPushFixPlusPack044
import Cube5.SPushFixPlusPack045
import Cube5.SPushFixPlusPack046
import Cube5.SPushFixPlusPack047
import Cube5.SPushFixPlusPack048
import Cube5.SPushFixPlusPack049

noncomputable section

namespace Cube5.SPushFix.PlusSet
open Network

def recipes : List Plan := (((((PlusPack000.recipes ++ (PlusPack001.recipes ++ PlusPack002.recipes)) ++ (PlusPack003.recipes ++ (PlusPack004.recipes ++ PlusPack005.recipes))) ++ ((PlusPack006.recipes ++ (PlusPack007.recipes ++ PlusPack008.recipes)) ++ (PlusPack009.recipes ++ (PlusPack010.recipes ++ PlusPack011.recipes)))) ++ (((PlusPack012.recipes ++ (PlusPack013.recipes ++ PlusPack014.recipes)) ++ (PlusPack015.recipes ++ (PlusPack016.recipes ++ PlusPack017.recipes))) ++ ((PlusPack018.recipes ++ (PlusPack019.recipes ++ PlusPack020.recipes)) ++ ((PlusPack021.recipes ++ PlusPack022.recipes) ++ (PlusPack023.recipes ++ PlusPack024.recipes))))) ++ ((((PlusPack025.recipes ++ (PlusPack026.recipes ++ PlusPack027.recipes)) ++ (PlusPack028.recipes ++ (PlusPack029.recipes ++ PlusPack030.recipes))) ++ ((PlusPack031.recipes ++ (PlusPack032.recipes ++ PlusPack033.recipes)) ++ (PlusPack034.recipes ++ (PlusPack035.recipes ++ PlusPack036.recipes)))) ++ (((PlusPack037.recipes ++ (PlusPack038.recipes ++ PlusPack039.recipes)) ++ (PlusPack040.recipes ++ (PlusPack041.recipes ++ PlusPack042.recipes))) ++ ((PlusPack043.recipes ++ (PlusPack044.recipes ++ PlusPack045.recipes)) ++ ((PlusPack046.recipes ++ PlusPack047.recipes) ++ (PlusPack048.recipes ++ PlusPack049.recipes))))))
theorem checked : SPushNet.Proven recipes := (SPushNet.append (SPushNet.append (SPushNet.append (SPushNet.append (SPushNet.append PlusPack000.checked (SPushNet.append PlusPack001.checked PlusPack002.checked)) (SPushNet.append PlusPack003.checked (SPushNet.append PlusPack004.checked PlusPack005.checked))) (SPushNet.append (SPushNet.append PlusPack006.checked (SPushNet.append PlusPack007.checked PlusPack008.checked)) (SPushNet.append PlusPack009.checked (SPushNet.append PlusPack010.checked PlusPack011.checked)))) (SPushNet.append (SPushNet.append (SPushNet.append PlusPack012.checked (SPushNet.append PlusPack013.checked PlusPack014.checked)) (SPushNet.append PlusPack015.checked (SPushNet.append PlusPack016.checked PlusPack017.checked))) (SPushNet.append (SPushNet.append PlusPack018.checked (SPushNet.append PlusPack019.checked PlusPack020.checked)) (SPushNet.append (SPushNet.append PlusPack021.checked PlusPack022.checked) (SPushNet.append PlusPack023.checked PlusPack024.checked))))) (SPushNet.append (SPushNet.append (SPushNet.append (SPushNet.append PlusPack025.checked (SPushNet.append PlusPack026.checked PlusPack027.checked)) (SPushNet.append PlusPack028.checked (SPushNet.append PlusPack029.checked PlusPack030.checked))) (SPushNet.append (SPushNet.append PlusPack031.checked (SPushNet.append PlusPack032.checked PlusPack033.checked)) (SPushNet.append PlusPack034.checked (SPushNet.append PlusPack035.checked PlusPack036.checked)))) (SPushNet.append (SPushNet.append (SPushNet.append PlusPack037.checked (SPushNet.append PlusPack038.checked PlusPack039.checked)) (SPushNet.append PlusPack040.checked (SPushNet.append PlusPack041.checked PlusPack042.checked))) (SPushNet.append (SPushNet.append PlusPack043.checked (SPushNet.append PlusPack044.checked PlusPack045.checked)) (SPushNet.append (SPushNet.append PlusPack046.checked PlusPack047.checked) (SPushNet.append PlusPack048.checked PlusPack049.checked))))))

end Cube5.SPushFix.PlusSet
