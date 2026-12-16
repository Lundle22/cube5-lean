import Cube5.CenterPushNSeats

namespace Cube5.CenterPushN
open CenterTriangle Book

private abbrev Entry := List Cell × List Cell × List CubeMove
private abbrev Row := List Cell × List Entry

private def proven (t : List Cell) : Bool :=
  match t with
  | [a,b,c] => (decide (c = 62) && allowed a b) || triples.contains t
  | _ => false

private theorem done_of (jobs : Jobs) {t : List Cell} (e : proven t = true) : Done t := by
  match t with
  | [a,b,c] =>
    rcases Bool.or_eq_true_iff.mp e with h | h
    · obtain ⟨rfl,h⟩ := show c = 62 ∧ allowed a b = true from by simpa using h
      exact obtainSeat jobs h
    exact jobs.other _ (List.contains_iff_mem.mp h)
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [proven] at e

private def Checked (r : Row) : Prop :=
  (∀ w ∈ r.2, proven w.1 = true ∧ Maps w.2.2 w.1 w.2.1 ∧
    w.2.1.length = 3 ∧ w.2.1.Nodup ∧ (∀ i ∈ w.2.1, i ∈ r.1)) ∧
  (∀ h ∈ r.1, h ≠ 62 → (∃ w ∈ r.2, h ∉ w.2.1) ∨
    (62 ∉ r.1 ∧ ∀ x ∈ r.1, ∀ y ∈ r.1, x ≠ h → y ≠ h → allowed x y = false))

set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 1000

private def r0 : List Row := [
  ([1,6,11,16,21],[([1,6,21],[1,6,21],[]),([1,11,16],[1,11,16],[])]),
  ([1,26,51,76,101],[]),
  ([2,7,12,17,22],[([2,7,17],[2,7,17],[]),([2,12,22],[2,12,22],[]),([7,12,17],[7,12,17],[])]),
  ([2,27,52,77,102],[]),
  ([2,32,62,92,122],[([2,32,62],[2,32,62],[]),([2,92,62],[2,92,62],[]),([32,92,62],[32,92,62],[])]),
  ([3,8,13,18,23],[([3,8,13],[3,8,13],[]),([3,18,23],[3,18,23],[])]),
  ([3,28,53,78,103],[]),
  ([4,8,12,16,20],[]),
  ([4,28,52,76,100],[]),
  ([4,34,64,94,124],[]),
  ([5,6,7,8,9],[([6,7,8],[6,7,8],[]),([3,18,23],[9,6,5],[.flipX,.flipY,.swapXY]),([3,8,13],[9,8,7],[.flipX,.flipY,.swapXY])]),
  ([5,30,55,80,105],[]),
  ([5,31,57,83,109],[([5,31,109],[5,31,109],[]),([5,57,83],[5,57,83],[])])]

private theorem t0 : ∀ r ∈ r0, Checked r := by
  unfold Checked Maps
  decide +kernel

private def r1 : List Row := [
  ([6,31,56,81,106],[([6,31,81],[6,31,81],[]),([6,56,106],[6,56,106],[])]),
  ([7,32,57,82,107],[([7,32,82],[7,32,82],[]),([7,57,107],[7,57,107],[])]),
  ([9,34,59,84,109],[]),
  ([10,11,12,13,14],[([2,12,22],[14,12,10],[.flipX,.flipY,.swapXY]),([7,12,17],[13,12,11],[.flipX,.flipY,.swapXY])]),
  ([10,35,60,85,110],[]),
  ([10,36,62,88,114],[([10,36,62],[10,36,62],[]),([10,36,62],[114,88,62],[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([11,36,61,86,111],[]),
  ([12,37,62,87,112],[([12,37,62],[12,37,62],[]),([87,112,62],[87,112,62],[])]),
  ([13,38,63,88,113],[]),
  ([14,38,62,86,110],[([2,32,62],[14,38,62],[.flipX,.flipY,.swapXY]),([2,92,62],[14,86,62],[.flipX,.flipY,.swapXY]),([32,92,62],[38,86,62],[.flipX,.flipY,.swapXY])]),
  ([14,39,64,89,114],[]),
  ([15,16,17,18,19],[([1,6,21],[19,18,15],[.flipX,.flipY,.swapXY]),([1,11,16],[19,17,16],[.flipX,.flipY,.swapXY]),([6,11,16],[18,17,16],[.flipX,.flipY,.swapXY])]),
  ([15,40,65,90,115],[])]

private theorem t1 : ∀ r ∈ r1, Checked r := by
  unfold Checked Maps
  decide +kernel

private def r2 : List Row := [
  ([15,41,67,93,119],[([15,41,67],[15,41,67],[]),([15,41,119],[119,93,15],[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([17,42,67,92,117],[([11,36,86],[17,42,92],[.flipX,.flipY,.swapXY]),([11,61,111],[17,67,117],[.flipX,.flipY,.swapXY])]),
  ([18,43,68,93,118],[([6,31,81],[18,43,93],[.flipX,.flipY,.swapXY]),([6,56,106],[18,68,118],[.flipX,.flipY,.swapXY])]),
  ([19,44,69,94,119],[]),
  ([20,40,60,80,100],[([20,40,80],[20,40,80],[]),([20,40,100],[20,40,100],[]),([20,40,80],[100,80,40],[.swapYZ]),([20,40,100],[100,80,20],[.swapYZ])]),
  ([20,45,70,95,120],[([20,70,120],[20,70,120],[]),([20,45,95],[20,45,95],[])]),
  ([20,46,72,98,124],[]),
  ([21,41,61,81,101],[]),
  ([21,46,71,96,121],[]),
  ([22,42,62,82,102],[([10,36,62],[22,42,62],[.flipX,.flipY,.swapXY]),([10,36,62],[102,82,62],[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([22,47,72,97,122],[]),
  ([23,43,63,83,103],[]),
  ([23,48,73,98,123],[])]

private theorem t2 : ∀ r ∈ r2, Checked r := by
  unfold Checked Maps
  decide +kernel

private def r3 : List Row := [
  ([25,26,27,28,29],[]),
  ([25,30,35,40,45],[]),
  ([25,31,37,43,49],[([5,31,109],[25,31,49],[.swapYZ]),([5,57,83],[25,37,43],[.swapYZ]),([5,57,83],[49,37,31],[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([26,31,36,41,46],[([31,36,41],[31,36,41],[]),([6,31,81],[26,31,41],[.swapYZ]),([6,56,106],[26,36,46],[.swapYZ])]),
  ([27,32,37,42,47],[([32,37,42],[32,37,42],[]),([7,32,82],[27,32,42],[.swapYZ]),([7,57,107],[27,37,47],[.swapYZ])]),
  ([29,34,39,44,49],[]),
  ([35,36,37,38,39],[]),
  ([40,41,42,43,44],[]),
  ([45,46,47,48,49],[]),
  ([50,51,52,53,54],[]),
  ([50,55,60,65,70],[]),
  ([50,56,62,68,74],[([10,36,62],[50,56,62],[.swapYZ]),([10,36,62],[74,68,62],[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([51,56,61,66,71],[])]

private theorem t3 : ∀ r ∈ r3, Checked r := by
  unfold Checked Maps
  decide +kernel

private def r4 : List Row := [
  ([52,57,62,67,72],[([12,37,62],[52,57,62],[.swapYZ]),([87,112,62],[67,72,62],[.swapYZ])]),
  ([53,58,63,68,73],[]),
  ([54,58,62,66,70],[([2,32,62],[54,58,62],[.flipX,.flipY,.swapXY,.swapYZ]),([2,92,62],[54,66,62],[.flipX,.flipY,.swapXY,.swapYZ]),([32,92,62],[58,66,62],[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([54,59,64,69,74],[]),
  ([55,56,57,58,59],[]),
  ([60,61,62,63,64],[([12,37,62],[64,63,62],[.flipX,.flipZ,.swapYZ,.swapXY]),([87,112,62],[61,60,62],[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([65,66,67,68,69],[]),
  ([70,71,72,73,74],[]),
  ([75,76,77,78,79],[]),
  ([75,80,85,90,95],[]),
  ([75,81,87,93,99],[([15,41,67],[99,93,87],[.flipX,.flipZ,.swapYZ,.swapXY]),([15,41,67],[75,81,87],[.swapYZ]),([15,41,119],[75,81,99],[.swapYZ])]),
  ([77,82,87,92,97],[([11,36,86],[77,82,92],[.flipX,.flipY,.swapXY,.swapYZ]),([11,61,111],[77,87,97],[.flipX,.flipY,.swapXY,.swapYZ]),([36,61,86],[82,87,92],[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([78,83,88,93,98],[([6,31,81],[78,83,93],[.flipX,.flipY,.swapXY,.swapYZ]),([6,56,106],[78,88,98],[.flipX,.flipY,.swapXY,.swapYZ]),([31,36,41],[83,88,93],[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])])]

private theorem t4 : ∀ r ∈ r4, Checked r := by
  unfold Checked Maps
  decide +kernel

private def r5 : List Row := [
  ([79,84,89,94,99],[]),
  ([80,81,82,83,84],[]),
  ([85,86,87,88,89],[]),
  ([95,96,97,98,99],[]),
  ([100,105,110,115,120],[]),
  ([100,106,112,118,124],[]),
  ([101,106,111,116,121],[]),
  ([102,107,112,117,122],[]),
  ([103,108,113,118,123],[]),
  ([105,106,107,108,109],[]),
  ([110,111,112,113,114],[]),
  ([115,116,117,118,119],[]),
  ([120,121,122,123,124],[])]

private theorem t5 : ∀ r ∈ r5, Checked r := by
  unfold Checked Maps
  decide +kernel

private def entries := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5

private theorem included :
    ∀ l ∈ lines, (∀ i ∈ l, ¬ goal i) → l ∈ entries.map Prod.fst := by
  unfold goal On
  decide +kernel

theorem lineUse (jobs : Jobs) {x y : Cell} (ok : allowed x y = true) : LineUse x y := by
  intro l hl clean h hm ne relevant
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (included l hl clean)
  have check : Checked r := by
    simp only [entries,List.mem_append] at hr
    rcases hr with ((((a|a)|a)|a)|a)|a
    · exact t0 _ a
    · exact t1 _ a
    · exact t2 _ a
    · exact t3 _ a
    · exact t4 _ a
    · exact t5 _ a
  rcases check.2 _ hm ne with ⟨w,hw,out⟩ | ⟨off,missing⟩
  · obtain ⟨first,map,len,nd,sub⟩ := check.1 w hw
    exact ⟨w.2.1,len,nd,fun i hi => ⟨sub i hi,fun eq => out (eq ▸ hi)⟩,
      moveDone (done_of jobs first) _ map⟩
  obtain ⟨xx,yy,hx,hy⟩ := relevant.resolve_left off
  rw [missing x xx y yy hx hy] at ok
  contradiction

theorem pair (jobs : Jobs) {x y : Cell} (ok : allowed x y = true) : Pair x y :=
  ⟨obtainSeat jobs ok,lineUse jobs ok⟩

end Cube5.CenterPushN
