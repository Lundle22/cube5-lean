import Cube5.SPushPack000
import Cube5.SPushPack001
import Cube5.SPushPack002
import Cube5.SPushPack003
import Cube5.SPushPack004
import Cube5.SPushPack005
import Cube5.SPushPack006
import Cube5.SPushPack007
import Cube5.SPushPack008
import Cube5.SPushPack009
import Cube5.SPushPack010
import Cube5.SPushPack011
import Cube5.SPushPack012
import Cube5.SPushPack013
import Cube5.SPushPack014
import Cube5.SPushPack015
import Cube5.SPushPack016
import Cube5.SPushPack017
import Cube5.SPushPack018

namespace Cube5.SPush.Set

def recipes : List Recipe := ((((Pack000.recipes ++ Pack001.recipes) ++ (Pack002.recipes ++ Pack003.recipes)) ++ ((Pack004.recipes ++ Pack005.recipes) ++ (Pack006.recipes ++ (Pack007.recipes ++ Pack008.recipes)))) ++ (((Pack009.recipes ++ Pack010.recipes) ++ (Pack011.recipes ++ (Pack012.recipes ++ Pack013.recipes))) ++ ((Pack014.recipes ++ Pack015.recipes) ++ (Pack016.recipes ++ (Pack017.recipes ++ Pack018.recipes)))))
theorem checked : Valid recipes := (SPush.append (SPush.append (SPush.append (SPush.append Pack000.checked Pack001.checked) (SPush.append Pack002.checked Pack003.checked)) (SPush.append (SPush.append Pack004.checked Pack005.checked) (SPush.append Pack006.checked (SPush.append Pack007.checked Pack008.checked)))) (SPush.append (SPush.append (SPush.append Pack009.checked Pack010.checked) (SPush.append Pack011.checked (SPush.append Pack012.checked Pack013.checked))) (SPush.append (SPush.append Pack014.checked Pack015.checked) (SPush.append Pack016.checked (SPush.append Pack017.checked Pack018.checked)))))

end Cube5.SPush.Set
