module

public import Lot.Core.Syntax

@[expose] public section

namespace Lot

def zFix : Expr :=
  let arm : Expr :=
    .lam (
      .app (.var 1) (
        .lam (
          .app (.app (.var 1) (.var 1)) (.var 0))))
  .lam (.app arm arm)

end Lot
