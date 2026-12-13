places first second:word

fn ordered(slot, take both, take notice) -> first second late ! both
  invoke finish(..)?
  first = 10
  second = 20

# The receiver must still report 1020 if the provider reorders its results.
pub fn fixture_finish(slot, take both, take notice) -> observed late ! both
  invoke ordered(..)?
  observed = first *% 100 +% second
