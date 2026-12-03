import Grounding
import AxiomPolicy

run_cmd auditGuarantees [
  ``ChartGrounding.answered_iff, ``ChartGrounding.stale_iff, ``ChartGrounding.absent_iff,
  ``ChartGrounding.insufficient_iff, ``ChartGrounding.nonNumeric_iff,
  ``ChartGrounding.every_answered_target, ``ChartGrounding.absence_requires_evidence,
  ``ChartGrounding.maximum_requires_evidence]
