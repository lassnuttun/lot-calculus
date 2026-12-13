import Lot.Demo.Syntax

#lot_trace let r = ref 0 in ((r := 1; 1) | 2) = 2

#lot let rec refs n = if (n > 0) then ref 0 :: refs (n - 1) else [] in
     let cols = refs 4 in let diag1 = refs 7 in let diag2 = refs 7 in
     let mark r = !r = 0; r := 1 in
     let rec place row =
       if (row < 4) then
         (let col = 0 | 1 | 2 | 3 in
          mark cols.(col); mark diag1.(row + col); mark diag2.(row - col + 3);
          col :: place (row + 1))
       else [] in
     one{place 0}

#lot let mark r = !r = 0; r := 1 in mark 3

#lot if (1 = 2) then 7 else ()
