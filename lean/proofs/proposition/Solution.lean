import Target
import Simplicial

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ l _ hn hconn hch hf z hz
  have hr := ChordalClique.robust_univ G hconn
  have hv := ChordalClique.has_vertex G hch
  have ho := ChordalClique.build_order G hv hf Finset.univ hr (by simpa using hn)
  exact ChordalClique.real_of_order G ho z hz
