import LJ.Cert.Data
import LJCheck.Pure

/-! Pure power `r⁻¹²`: residuals at the nodes, dual origin, sine product, tail. -/

namespace LJCert

theorem pureRes_ok : LJCheck.pureRes quadS refPS = true := by native_decide
theorem pureOrigin_ok : LJCheck.pureOrigin quadS refPS = true := by native_decide
theorem pureP_ok : LJCheck.pureP quadS = true := by native_decide
theorem pureTail_ok : LJCheck.pureTail refPS = true := by native_decide

end LJCert
