import Cube5.NormalSeatsAll

open Cube5

#check NormalSeats.seats
#print axioms NormalSeats.seats

example : ∀ x y, CenterPushN.chosen x y = true → CenterPushN.Done [x,y,62] :=
    NormalSeats.seats

example : ∀ x y, CenterPushN.chosen x y = true →
    Safe (On [91,x,y,62]) (On [33,104,24,0]) :=
    NormalSeats.seats

