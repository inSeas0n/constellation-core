-- Negative Control 78: CRM Clipped-IPS LCB gate MUST reject promotion when lcb <= incumbent despite ipsMean > incumbent.
import ConstellationCore.Wave87Canon

open ConstellationCore.Wave87Canon

theorem neg_78_wave87_crm_unpenalized_lcb_admitted :
    crmAdmitPolicy (PedQ.fromFrac 4 5) (PedQ.fromFrac 1 5) (PedQ.fromFrac 7 10) = true := by
  decide
