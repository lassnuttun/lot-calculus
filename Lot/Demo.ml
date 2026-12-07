let cap1 = ref 5 and cap2 = ref 4

let use c t = if !c >= t then (c := !c - t; true) else false

let rec assign = function
  | [] -> Some []
  | t :: rest ->
    let attempt c id =
      if use c t then
        match assign rest with
        | Some ws -> Some (id :: ws)
        | None -> c := !c + t; None
      else None
    in
    match attempt cap1 1 with
    | Some ws -> Some ws
    | None -> attempt cap2 2

let () =
  match assign [2; 2; 5] with
  | Some ws ->
    Printf.printf "workers: [%s], capacities: %d %d\n"
      (String.concat "; " (List.map string_of_int ws)) !cap1 !cap2
  | None -> print_endline "no assignment"
