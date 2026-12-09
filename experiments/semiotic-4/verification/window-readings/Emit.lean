import WindowReadings
open WindowReadings

def field : Endpoint → String
  | .minimum => "minimum"
  | .maximum => "maximum"

def main : IO Unit := do
  IO.println "// Generated from semiotic-math-lab verification/window-readings/Emit.lean."
  IO.println "export function windowExceeds(quantifier, range, threshold) {"
  IO.println ("  const endpoint = quantifier === \"any\" ? range." ++ field (boundary .any) ++
    " : range." ++ field (boundary .all))
  IO.println "  return endpoint > threshold"
  IO.println "}"
