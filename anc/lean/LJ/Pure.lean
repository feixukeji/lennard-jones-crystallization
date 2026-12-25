import LJ.Minorant
import LJ.Unconditional
import LJ.Cert.PureRes
import LJ.Cert.PureCells0A
import LJ.Cert.PureCells0B
import LJ.Cert.PureCells0C
import LJ.Cert.PureCells1A
import LJ.Cert.PureCells1B
import LJ.Cert.PureCells1C

/-!
# The sharp minorants, unconditionally

`sharpMinorant` is Theorem 1.2 for `(12, 6)`, `pureMinorant` is Proposition 4.3.
-/

namespace LJ

/-- The numerical certificate for the pure power `r⁻¹²`. -/
theorem pureCertificate : @Certificate purePot :=
  LJCheck.pureCertificate_of_checks LJCert.quadS LJCert.refPS LJCert.invS LJCert.quad_ok
    LJCert.block_ok LJCert.pureRes_ok LJCert.pureOrigin_ok LJCert.pureP_ok LJCert.pureTail_ok
    (LJCheck.pureCover LJCert.pureCells0A LJCert.pureCells0B LJCert.pureCells0C)
    (LJCheck.pureCover LJCert.pureCells1A LJCert.pureCells1B LJCert.pureCells1C)

theorem sharpMinorant : SharpMinorant := sharpMinorant_of_certificate certificate

theorem pureMinorant : PureMinorant := pureMinorant_of_certificate pureCertificate

end LJ
