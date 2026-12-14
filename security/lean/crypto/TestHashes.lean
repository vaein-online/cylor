/- Digest fault injection for native fixture drivers only. -/
import Cylor.Crypto

namespace Cylor.Crypto.Test

/-- Fail call number `n`, counting from zero across both digest functions
as `Crypto.failAt` does. Advance before throwing so a retry would succeed. -/
def failOnce (n : Nat) (inner : Hashes IO) : IO (Hashes IO) := do
  let made ← IO.mkRef 0
  let call (digest : ByteArray → IO Digest64) (input : ByteArray) : IO Digest64 := do
    let now ← made.modifyGet fun count => (count, count + 1)
    if now == n then throw <| IO.userError s!"digest call {n} failed"
    digest input
  return ⟨call inner.sha512, call inner.sha3_512⟩

end Cylor.Crypto.Test
