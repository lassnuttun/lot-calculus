import Lot.Demo.Syntax

#lot let cap1 = ref 5 in let cap2 = ref 4 in
     let use c t = c := !c - t; !c >= 0 in
     let assign t = (use cap1 t; 1) | (use cap2 t; 2) in
     one{[assign 2; assign 2; assign 5]}

#lot_trace let c = ref 4 in (c := !c - 5; !c >= 0) | (c := !c - 2; !c >= 0)

#lot let cap1 = ref 5 in let cap2 = ref 4 in
     let use c t = c := !c - t; !c >= 0 in
     let assign t = (use cap1 t; 1) | (use cap2 t; 2) in
     assign

#lot let cap1 = ref 5 in let cap2 = ref 4 in
     let use c t = c := !c - t; !c >= 0 in
     let assign t = (use cap1 t; 1) | (use cap2 t; 2) in
     one{[assign 2; assign (); assign 5]}

#lot let cap1 = ref 5 in let cap2 = ref 4 in
     let use c t = c := !c - t; !c >= 0 in
     let assign t = (use cap1 t; 1) | (use cap2 t; ()) in
     one{[assign 2; assign 2; assign 5]}
