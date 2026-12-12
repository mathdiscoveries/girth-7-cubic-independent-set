module

public import CubicGirth.Girth8Cert

set_option autoImplicit false

@[expose] public section

namespace CubicGirth

set_option maxHeartbeats 4000000 in
theorem g8Slice2_ok :
    ((g8SortedTriples.drop 28).take 14).all (fun t => checkG8TripleAll13 t.1 t.2.1 t.2.2) = true := by
  decide

end CubicGirth
