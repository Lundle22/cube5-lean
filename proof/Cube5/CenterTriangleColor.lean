import Cube5.Colors
namespace Cube5.CenterTriangle

private def table : List (Fin 4) := [
  0,1,2,1,0,3,0,1,2,1,2,1,0,1,2,3,2,1,0,1,0,3,2,3,0,
  3,0,1,2,1,2,3,0,1,2,1,2,3,0,1,0,3,2,3,0,3,0,1,2,3,
  2,1,0,1,2,1,2,3,0,1,0,3,2,3,0,1,0,3,2,1,2,1,0,1,2,
  3,2,1,0,1,0,3,2,3,0,1,0,3,2,1,2,1,0,3,2,3,2,1,0,3,
  0,3,2,3,0,3,0,1,2,3,2,1,0,1,2,3,2,1,0,3,0,3,2,3,0]

def color (p : Cell) : Fin 4 := (table[p.val]?).getD 0

def pick : List Cell → Prop := Colors.byPalette color

theorem design : Exchange.Design 4 pick := Colors.palette_ok color

end Cube5.CenterTriangle
