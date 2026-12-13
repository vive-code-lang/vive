# Test helper: reads the root but receives no anchored duty or issuer authority.
pub proc fixture_measure_root(slot:slice<word>, size?:word) ok slot size err slot size
  slice.len size slot
  return ok
end
