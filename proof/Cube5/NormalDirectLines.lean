import Cube5.NormalDirectCore

namespace Cube5.NormalDirect
open CenterTriangle CenterTriangle.Sharp CenterPushN Book Delay
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 2000

private abbrev Link (ms : List CubeMove) (xs ys : List Cell) :=
  (∀ i ∈ xs, act ms i ∈ ys) ∧ (∀ i ∈ ys, i ∈ xs.map (act ms))

private theorem shift {ms : List CubeMove} {xs ys : List Cell} {g : Cell → Cell}
    (u : LineAutomorphism (act ms) g) (ok : Link ms xs ys) : On xs ∘ g = On ys := by
  rw [on_map u]
  funext p
  apply propext
  refine ⟨?_,ok.2 p⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ok.1 _ hi

private theorem send {a b : Marks} {f g : Cell → Cell} (iso : LineAutomorphism f g)
    (h : Answer a b) : Answer (a ∘ g) (b ∘ g) := by
  rcases h with full | ⟨q,free,safe⟩
  · exact .inl (fun p hp => full (g p) hp)
  refine .inr ⟨f q,?_,?_⟩
  · change Free a b (g (f q))
    rwa [iso.left]
  rw [iso.symm.put,iso.left]
  exact safe.relabel iso.symm

private abbrev Central := List Cell × List (List Cell × List Cell × List CubeMove)

private def centers : List Central := [
  ([2,32,62,92,122],[([2,32,62],[2,32,62],[]),([2,92,62],[2,92,62],[]),([32,92,62],[32,92,62],[])]),
  ([10,36,62,88,114],[([10,36,62],[10,36,62],[]),([10,36,62],[114,88,62],[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([12,37,62,87,112],[([12,37,62],[12,37,62],[]),([87,112,62],[87,112,62],[])]),
  ([14,38,62,86,110],[([2,32,62],[14,38,62],[.flipX,.flipY,.swapXY]),([2,92,62],[14,86,62],[.flipX,.flipY,.swapXY]),([32,92,62],[38,86,62],[.flipX,.flipY,.swapXY])]),
  ([22,42,62,82,102],[([10,36,62],[22,42,62],[.flipX,.flipY,.swapXY]),([10,36,62],[102,82,62],[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([50,56,62,68,74],[([10,36,62],[50,56,62],[.swapYZ]),([10,36,62],[74,68,62],[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([52,57,62,67,72],[([12,37,62],[52,57,62],[.swapYZ]),([87,112,62],[67,72,62],[.swapYZ])]),
  ([54,58,62,66,70],[([2,32,62],[54,58,62],[.flipX,.flipY,.swapXY,.swapYZ]),([2,92,62],[54,66,62],[.flipX,.flipY,.swapXY,.swapYZ]),([32,92,62],[58,66,62],[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([60,61,62,63,64],[([12,37,62],[64,63,62],[.flipX,.flipZ,.swapYZ,.swapXY]),([87,112,62],[61,60,62],[.flipX,.flipZ,.swapYZ,.swapXY])])]

private abbrev CentralOk (r : Central) :=
  (∀ t ∈ r.2, (∃ i ∈ t.1, ∃ j ∈ t.1, t.1 = [i,j,62] ∧ allowed i j = true) ∧
    Maps t.2.2 t.1 t.2.1 ∧ t.2.1.length = 3 ∧ t.2.1.Nodup ∧ (∀ i ∈ t.2.1, i ∈ r.1)) ∧
  ∀ h ∈ r.1, h ≠ 62 → ∃ t ∈ r.2, h ∉ t.2.1

private theorem centers_ok : ∀ r ∈ centers, CentralOk r := by
  unfold CentralOk Maps
  decide +kernel

private abbrev Side := List Cell × List (Cell × (List Cell × Cell) × List CubeMove)
private abbrev SideOk (r : Side) :=
  62 ∉ r.1 ∧
  (∀ t ∈ r.2, t.2.1 ∈ cases42 ∧
    Link t.2.2 (91 :: t.2.1.1) (91 :: 62 :: r.1.erase t.1) ∧
    Link t.2.2 (t.2.1.2 :: pieces) (t.1 :: pieces)) ∧
  (∀ h ∈ r.1, (∃ t ∈ r.2, t.1 = h) ∨
    ∀ x ∈ r.1, ∀ y ∈ r.1, x ≠ h → y ≠ h → allowed x y = false)

private def rows0 : List Side := [
  ([1,6,11,16,21],[(1,([6,11,16,21,62],1),[]),(6,([1,11,16,21,62],6),[]),(11,([1,6,16,21,62],11),[]),(16,([1,6,11,21,62],16),[]),(21,([1,6,11,16,62],21),[])]),
  ([1,26,51,76,101],[(1,([6,11,16,21,62],1),[.swapYZ]),(26,([1,11,16,21,62],6),[.swapYZ]),(51,([1,6,16,21,62],11),[.swapYZ]),(76,([1,6,11,21,62],16),[.swapYZ]),(101,([1,6,11,16,62],21),[.swapYZ])]),
  ([2,7,12,17,22],[(2,([7,12,17,22,62],2),[]),(7,([2,12,17,22,62],7),[]),(12,([2,7,17,22,62],12),[]),(17,([2,7,12,22,62],17),[]),(22,([2,7,12,17,62],22),[])]),
  ([2,27,52,77,102],[(2,([7,12,17,22,62],2),[.swapYZ]),(27,([2,12,17,22,62],7),[.swapYZ]),(52,([2,7,17,22,62],12),[.swapYZ]),(77,([2,7,12,22,62],17),[.swapYZ]),(102,([2,7,12,17,62],22),[.swapYZ])]),
  ([3,8,13,18,23],[(3,([5,6,7,8,62],9),[.flipX,.flipY,.swapXY]),(8,([3,13,18,23,62],8),[]),(13,([3,8,18,23,62],13),[]),(18,([3,8,13,23,62],18),[]),(23,([3,8,13,18,62],23),[])]),
  ([3,28,53,78,103],[(3,([5,6,7,8,62],9),[.flipX,.flipY,.swapXY,.swapYZ]),(28,([3,13,18,23,62],8),[.swapYZ]),(53,([3,8,18,23,62],13),[.swapYZ]),(78,([3,8,13,23,62],18),[.swapYZ]),(103,([3,8,13,18,62],23),[.swapYZ])]),
  ([4,8,12,16,20],[]),
  ([4,28,52,76,100],[]),
  ([4,34,64,94,124],[]),
  ([5,6,7,8,9],[(5,([3,8,13,18,62],23),[.flipX,.flipY,.swapXY]),(6,([3,8,13,23,62],18),[.flipX,.flipY,.swapXY]),(7,([3,8,18,23,62],13),[.flipX,.flipY,.swapXY]),(8,([3,13,18,23,62],8),[.flipX,.flipY,.swapXY]),(9,([5,6,7,8,62],9),[])]),
  ([5,30,55,80,105],[]),
  ([5,31,57,83,109],[(5,([5,31,57,62,83],109),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(31,([5,31,57,62,109],83),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(57,([5,31,62,83,109],57),[]),(83,([5,31,57,62,109],83),[]),(109,([5,31,57,62,83],109),[])])]

private theorem good0 : ∀ r ∈ rows0, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def rows1 : List Side := [
  ([6,31,56,81,106],[(6,([31,36,41,46,62],26),[.swapYZ]),(31,([6,56,62,81,106],31),[]),(56,([6,31,62,81,106],56),[]),(81,([6,31,56,62,106],81),[]),(106,([6,31,56,62,81],106),[])]),
  ([7,32,57,82,107],[(7,([32,37,42,47,62],27),[.swapYZ]),(32,([7,57,62,82,107],32),[]),(57,([7,32,62,82,107],57),[]),(82,([7,32,57,62,107],82),[]),(107,([7,32,57,62,82],107),[])]),
  ([9,34,59,84,109],[(9,([5,6,7,8,62],9),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(34,([3,13,18,23,62],8),[.flipX,.flipZ,.swapYZ,.swapXY]),(59,([3,8,18,23,62],13),[.flipX,.flipZ,.swapYZ,.swapXY]),(84,([3,8,13,23,62],18),[.flipX,.flipZ,.swapYZ,.swapXY]),(109,([3,8,13,18,62],23),[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([10,11,12,13,14],[(10,([2,7,12,17,62],22),[.flipX,.flipY,.swapXY]),(11,([2,7,12,22,62],17),[.flipX,.flipY,.swapXY]),(12,([2,7,17,22,62],12),[.flipX,.flipY,.swapXY]),(13,([2,12,17,22,62],7),[.flipX,.flipY,.swapXY]),(14,([7,12,17,22,62],2),[.flipX,.flipY,.swapXY])]),
  ([10,35,60,85,110],[]),
  ([11,36,61,86,111],[(11,([36,61,62,86,111],11),[]),(36,([11,61,62,86,111],36),[]),(61,([11,36,62,86,111],61),[]),(86,([11,36,61,62,111],86),[]),(111,([11,36,61,62,86],111),[])]),
  ([13,38,63,88,113],[(13,([32,37,42,47,62],27),[.flipX,.flipZ,.swapYZ,.swapXY]),(38,([7,57,62,82,107],32),[.flipX,.flipY,.swapXY]),(63,([7,32,62,82,107],57),[.flipX,.flipY,.swapXY]),(88,([7,32,57,62,107],82),[.flipX,.flipY,.swapXY]),(113,([7,32,57,62,82],107),[.flipX,.flipY,.swapXY])]),
  ([14,39,64,89,114],[(14,([7,12,17,22,62],2),[.flipX,.flipZ,.swapYZ,.swapXY]),(39,([2,12,17,22,62],7),[.flipX,.flipZ,.swapYZ,.swapXY]),(64,([2,7,17,22,62],12),[.flipX,.flipZ,.swapYZ,.swapXY]),(89,([2,7,12,22,62],17),[.flipX,.flipZ,.swapYZ,.swapXY]),(114,([2,7,12,17,62],22),[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([15,16,17,18,19],[(15,([1,6,11,16,62],21),[.flipX,.flipY,.swapXY]),(16,([1,6,11,21,62],16),[.flipX,.flipY,.swapXY]),(17,([1,6,16,21,62],11),[.flipX,.flipY,.swapXY]),(18,([1,11,16,21,62],6),[.flipX,.flipY,.swapXY]),(19,([6,11,16,21,62],1),[.flipX,.flipY,.swapXY])]),
  ([15,40,65,90,115],[]),
  ([15,41,67,93,119],[(15,([15,41,62,67,93],119),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(41,([15,41,62,67,119],93),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(67,([15,41,62,93,119],67),[]),(93,([15,41,62,67,119],93),[]),(119,([15,41,62,67,93],119),[])]),
  ([17,42,67,92,117],[(17,([36,61,62,86,111],11),[.flipX,.flipY,.swapXY]),(42,([11,61,62,86,111],36),[.flipX,.flipY,.swapXY]),(67,([11,36,62,86,111],61),[.flipX,.flipY,.swapXY]),(92,([11,36,61,62,111],86),[.flipX,.flipY,.swapXY]),(117,([11,36,61,62,86],111),[.flipX,.flipY,.swapXY])])]

private theorem good1 : ∀ r ∈ rows1, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def rows2 : List Side := [
  ([18,43,68,93,118],[(18,([31,36,41,46,62],26),[.flipX,.flipZ,.swapYZ,.swapXY]),(43,([6,56,62,81,106],31),[.flipX,.flipY,.swapXY]),(68,([6,31,62,81,106],56),[.flipX,.flipY,.swapXY]),(93,([6,31,56,62,106],81),[.flipX,.flipY,.swapXY]),(118,([6,31,56,62,81],106),[.flipX,.flipY,.swapXY])]),
  ([19,44,69,94,119],[(19,([6,11,16,21,62],1),[.flipX,.flipZ,.swapYZ,.swapXY]),(44,([1,11,16,21,62],6),[.flipX,.flipZ,.swapYZ,.swapXY]),(69,([1,6,16,21,62],11),[.flipX,.flipZ,.swapYZ,.swapXY]),(94,([1,6,11,21,62],16),[.flipX,.flipZ,.swapYZ,.swapXY]),(119,([1,6,11,16,62],21),[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([20,40,60,80,100],[(20,([20,40,60,62,80],100),[.swapYZ]),(40,([20,40,60,62,100],80),[.swapYZ]),(60,([20,40,62,80,100],60),[]),(80,([20,40,60,62,100],80),[]),(100,([20,40,60,62,80],100),[])]),
  ([20,45,70,95,120],[(45,([20,62,70,95,120],45),[]),(70,([20,45,62,95,120],70),[]),(95,([20,45,62,70,120],95),[])]),
  ([20,46,72,98,124],[(20,([20,40,60,62,80],100),[.flipX,.flipZ,.swapYZ,.swapXY]),(46,([20,40,60,62,100],80),[.flipX,.flipZ,.swapYZ,.swapXY]),(72,([20,40,62,80,100],60),[.flipX,.flipY,.swapXY]),(98,([20,40,60,62,100],80),[.flipX,.flipY,.swapXY]),(124,([20,40,60,62,80],100),[.flipX,.flipY,.swapXY])]),
  ([21,41,61,81,101],[(21,([15,41,62,67,93],119),[.flipX,.flipY,.swapXY,.swapYZ]),(41,([15,41,62,67,119],93),[.flipX,.flipY,.swapXY,.swapYZ]),(61,([15,41,62,93,119],67),[.flipX,.flipY,.swapXY]),(81,([15,41,62,67,119],93),[.flipX,.flipY,.swapXY]),(101,([15,41,62,67,93],119),[.flipX,.flipY,.swapXY])]),
  ([21,46,71,96,121],[]),
  ([22,47,72,97,122],[]),
  ([23,43,63,83,103],[(23,([5,31,57,62,83],109),[.flipX,.flipY,.swapXY,.swapYZ]),(43,([5,31,57,62,109],83),[.flipX,.flipY,.swapXY,.swapYZ]),(63,([5,31,62,83,109],57),[.flipX,.flipY,.swapXY]),(83,([5,31,57,62,109],83),[.flipX,.flipY,.swapXY]),(103,([5,31,57,62,83],109),[.flipX,.flipY,.swapXY])]),
  ([23,48,73,98,123],[]),
  ([25,26,27,28,29],[(25,([3,8,13,18,62],23),[.flipX,.flipY,.swapXY,.swapYZ]),(26,([3,8,13,23,62],18),[.flipX,.flipY,.swapXY,.swapYZ]),(27,([3,8,18,23,62],13),[.flipX,.flipY,.swapXY,.swapYZ]),(28,([3,13,18,23,62],8),[.flipX,.flipY,.swapXY,.swapYZ]),(29,([5,6,7,8,62],9),[.swapYZ])]),
  ([25,30,35,40,45],[])]

private theorem good2 : ∀ r ∈ rows2, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def rows3 : List Side := [
  ([25,31,37,43,49],[(25,([5,31,57,62,83],109),[.flipX,.flipZ,.swapYZ,.swapXY]),(31,([5,31,57,62,109],83),[.flipX,.flipZ,.swapYZ,.swapXY]),(37,([5,31,62,83,109],57),[.swapYZ]),(43,([5,31,57,62,109],83),[.swapYZ]),(49,([5,31,57,62,83],109),[.swapYZ])]),
  ([26,31,36,41,46],[(26,([31,36,41,46,62],26),[]),(31,([6,56,62,81,106],31),[.swapYZ]),(36,([6,31,62,81,106],56),[.swapYZ]),(41,([6,31,56,62,106],81),[.swapYZ]),(46,([6,31,56,62,81],106),[.swapYZ])]),
  ([27,32,37,42,47],[(27,([32,37,42,47,62],27),[]),(32,([7,57,62,82,107],32),[.swapYZ]),(37,([7,32,62,82,107],57),[.swapYZ]),(42,([7,32,57,62,107],82),[.swapYZ]),(47,([7,32,57,62,82],107),[.swapYZ])]),
  ([29,34,39,44,49],[(29,([5,6,7,8,62],9),[.flipX,.flipZ,.swapYZ,.swapXY]),(34,([3,13,18,23,62],8),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(39,([3,8,18,23,62],13),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(44,([3,8,13,23,62],18),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(49,([3,8,13,18,62],23),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([35,36,37,38,39],[(35,([7,32,57,62,82],107),[.flipX,.flipZ,.swapYZ,.swapXY]),(36,([7,32,57,62,107],82),[.flipX,.flipZ,.swapYZ,.swapXY]),(37,([7,32,62,82,107],57),[.flipX,.flipZ,.swapYZ,.swapXY]),(38,([7,57,62,82,107],32),[.flipX,.flipZ,.swapYZ,.swapXY]),(39,([32,37,42,47,62],27),[.flipX,.flipY,.swapXY])]),
  ([40,41,42,43,44],[(40,([6,31,56,62,81],106),[.flipX,.flipZ,.swapYZ,.swapXY]),(41,([6,31,56,62,106],81),[.flipX,.flipZ,.swapYZ,.swapXY]),(42,([6,31,62,81,106],56),[.flipX,.flipZ,.swapYZ,.swapXY]),(43,([6,56,62,81,106],31),[.flipX,.flipZ,.swapYZ,.swapXY]),(44,([31,36,41,46,62],26),[.flipX,.flipY,.swapXY])]),
  ([45,46,47,48,49],[]),
  ([50,51,52,53,54],[(50,([2,7,12,17,62],22),[.flipX,.flipY,.swapXY,.swapYZ]),(51,([2,7,12,22,62],17),[.flipX,.flipY,.swapXY,.swapYZ]),(52,([2,7,17,22,62],12),[.flipX,.flipY,.swapXY,.swapYZ]),(53,([2,12,17,22,62],7),[.flipX,.flipY,.swapXY,.swapYZ]),(54,([7,12,17,22,62],2),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([50,55,60,65,70],[]),
  ([51,56,61,66,71],[(51,([36,61,62,86,111],11),[.swapYZ]),(56,([11,61,62,86,111],36),[.swapYZ]),(61,([11,36,62,86,111],61),[.swapYZ]),(66,([11,36,61,62,111],86),[.swapYZ]),(71,([11,36,61,62,86],111),[.swapYZ])]),
  ([53,58,63,68,73],[(53,([32,37,42,47,62],27),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(58,([7,57,62,82,107],32),[.flipX,.flipY,.swapXY,.swapYZ]),(63,([7,32,62,82,107],57),[.flipX,.flipY,.swapXY,.swapYZ]),(68,([7,32,57,62,107],82),[.flipX,.flipY,.swapXY,.swapYZ]),(73,([7,32,57,62,82],107),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([54,59,64,69,74],[(54,([7,12,17,22,62],2),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(59,([2,12,17,22,62],7),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(64,([2,7,17,22,62],12),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(69,([2,7,12,22,62],17),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(74,([2,7,12,17,62],22),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])])]

private theorem good3 : ∀ r ∈ rows3, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def rows4 : List Side := [
  ([55,56,57,58,59],[(55,([7,32,57,62,82],107),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(56,([7,32,57,62,107],82),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(57,([7,32,62,82,107],57),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(58,([7,57,62,82,107],32),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(59,([32,37,42,47,62],27),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([65,66,67,68,69],[(65,([11,36,61,62,86],111),[.flipX,.flipZ,.swapYZ,.swapXY]),(66,([11,36,61,62,111],86),[.flipX,.flipZ,.swapYZ,.swapXY]),(67,([11,36,62,86,111],61),[.flipX,.flipZ,.swapYZ,.swapXY]),(68,([11,61,62,86,111],36),[.flipX,.flipZ,.swapYZ,.swapXY]),(69,([36,61,62,86,111],11),[.flipX,.flipZ,.swapYZ,.swapXY])]),
  ([70,71,72,73,74],[]),
  ([75,76,77,78,79],[(75,([1,6,11,16,62],21),[.flipX,.flipY,.swapXY,.swapYZ]),(76,([1,6,11,21,62],16),[.flipX,.flipY,.swapXY,.swapYZ]),(77,([1,6,16,21,62],11),[.flipX,.flipY,.swapXY,.swapYZ]),(78,([1,11,16,21,62],6),[.flipX,.flipY,.swapXY,.swapYZ]),(79,([6,11,16,21,62],1),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([75,80,85,90,95],[]),
  ([75,81,87,93,99],[(75,([15,41,62,67,93],119),[.flipX,.flipZ,.swapYZ,.swapXY]),(81,([15,41,62,67,119],93),[.flipX,.flipZ,.swapYZ,.swapXY]),(87,([15,41,62,93,119],67),[.swapYZ]),(93,([15,41,62,67,119],93),[.swapYZ]),(99,([15,41,62,67,93],119),[.swapYZ])]),
  ([77,82,87,92,97],[(77,([36,61,62,86,111],11),[.flipX,.flipY,.swapXY,.swapYZ]),(82,([11,61,62,86,111],36),[.flipX,.flipY,.swapXY,.swapYZ]),(87,([11,36,62,86,111],61),[.flipX,.flipY,.swapXY,.swapYZ]),(92,([11,36,61,62,111],86),[.flipX,.flipY,.swapXY,.swapYZ]),(97,([11,36,61,62,86],111),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([78,83,88,93,98],[(78,([31,36,41,46,62],26),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(83,([6,56,62,81,106],31),[.flipX,.flipY,.swapXY,.swapYZ]),(88,([6,31,62,81,106],56),[.flipX,.flipY,.swapXY,.swapYZ]),(93,([6,31,56,62,106],81),[.flipX,.flipY,.swapXY,.swapYZ]),(98,([6,31,56,62,81],106),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([79,84,89,94,99],[(79,([6,11,16,21,62],1),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(84,([1,11,16,21,62],6),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(89,([1,6,16,21,62],11),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(94,([1,6,11,21,62],16),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(99,([1,6,11,16,62],21),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([80,81,82,83,84],[(80,([6,31,56,62,81],106),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(81,([6,31,56,62,106],81),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(82,([6,31,62,81,106],56),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(83,([6,56,62,81,106],31),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(84,([31,36,41,46,62],26),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([85,86,87,88,89],[(85,([11,36,61,62,86],111),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(86,([11,36,61,62,111],86),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(87,([11,36,62,86,111],61),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(88,([11,61,62,86,111],36),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(89,([36,61,62,86,111],11),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY])]),
  ([95,96,97,98,99],[])]

private theorem good4 : ∀ r ∈ rows4, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def rows5 : List Side := [
  ([100,105,110,115,120],[(105,([20,62,70,95,120],45),[.swapYZ]),(110,([20,45,62,95,120],70),[.swapYZ]),(115,([20,45,62,70,120],95),[.swapYZ])]),
  ([100,106,112,118,124],[(100,([20,40,60,62,80],100),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(106,([20,40,60,62,100],80),[.flipX,.flipZ,.swapXY,.swapYZ,.swapXY]),(112,([20,40,62,80,100],60),[.flipX,.flipY,.swapXY,.swapYZ]),(118,([20,40,60,62,100],80),[.flipX,.flipY,.swapXY,.swapYZ]),(124,([20,40,60,62,80],100),[.flipX,.flipY,.swapXY,.swapYZ])]),
  ([101,106,111,116,121],[]),
  ([102,107,112,117,122],[]),
  ([103,108,113,118,123],[]),
  ([105,106,107,108,109],[]),
  ([110,111,112,113,114],[]),
  ([115,116,117,118,119],[]),
  ([120,121,122,123,124],[(121,([20,45,62,70,120],95),[.flipX,.flipZ,.swapYZ,.swapXY]),(122,([20,45,62,95,120],70),[.flipX,.flipZ,.swapYZ,.swapXY]),(123,([20,62,70,95,120],45),[.flipX,.flipZ,.swapYZ,.swapXY])])]

private theorem good5 : ∀ r ∈ rows5, SideOk r := by
  unfold SideOk Link
  decide +kernel

private def sides := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5


private theorem covered :
    ∀ l ∈ lines, (∀ i ∈ l, ¬ goal i) →
      l ∈ centers.map Prod.fst ∨ l ∈ sides.map Prod.fst := by
  unfold goal On
  decide +kernel

theorem service (jobs : Jobs) {x y : Cell} (ok : allowed x y = true) : Service x y := by
  intro l hl clean h hm ne relevant
  rcases covered l hl clean with core | edge
  · right
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp core
    have check := centers_ok r hr
    obtain ⟨t,ht,out⟩ := check.2 h hm ne
    obtain ⟨⟨i,_,j,_,eq,allowed⟩,maps,len,nd,sub⟩ := check.1 t ht
    have valid : Done t.1 := by rw [eq]; exact seat jobs allowed
    exact ⟨t.2.1,len,nd,fun p hp => ⟨sub p hp,fun e => out (e ▸ hp)⟩,
      moveDone valid _ maps⟩
  left
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp edge
  have check : SideOk r := by
    simp only [sides,List.mem_append] at hr
    rcases hr with (((((h0|h1)|h2)|h3)|h4)|h5)
    · exact good0 _ h0
    · exact good1 _ h1
    · exact good2 _ h2
    · exact good3 _ h3
    · exact good4 _ h4
    · exact good5 _ h5

  refine ⟨check.1,?_⟩
  rcases check.2.2 h hm with ⟨t,ht,rfl⟩ | miss
  · obtain ⟨rep,left,right⟩ := check.2.1 t ht
    obtain ⟨g,u⟩ := reversible t.2.2
    have ans := send u (jobs.other _ rep)
    rw [shift u left,shift u right] at ans
    exact ans
  obtain ⟨hx,hy,nx,ny⟩ := relevant.resolve_left check.1
  rw [miss x hx y hy nx ny] at ok
  contradiction

end Cube5.NormalDirect
#print axioms Cube5.NormalDirect.service
