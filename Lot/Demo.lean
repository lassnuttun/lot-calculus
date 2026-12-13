import Lot.Demo.Syntax

#lot let cap1 = ref 5 in let cap2 = ref 4 in
     let use c t = c := !c - t; !c >= 0 in
     let rec assign ts i =
       if (let t = ts.(i)) then ((use cap1 t; 1) | (use cap2 t; 2)) :: assign ts (i + 1)
       else [] in
     one{assign [2; 2; 5] 0}

#lot_trace let r = ref 0 in ((r := 1; 1) | 2) = 2

#lot let use c t = c := !c - t; !c >= 0 in use (ref 4) ()

#lot if (1 = 2) then 7 else ()
