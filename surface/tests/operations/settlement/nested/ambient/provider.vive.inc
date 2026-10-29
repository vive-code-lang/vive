# Test helper: reads the root but receives no anchored duty or issuer authority.
proc fixture_measure_root in slot:slice<word> size?:word ok slot size err slot size
  slice.len size slot
  return ok
end
