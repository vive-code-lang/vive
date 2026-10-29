# Test adapter from the existing Surface scalar Result ABI to the Core control ABI.
import emitted.vive

proc escape_two in a:word b:word left_tag:word right_tag:word result?:word ok = result err =
  locals tag:word payload:word
  call surface_export a b left_tag right_tag tag payload else refused
  eq tag 0 -> completed refused
completed:
  set result payload
  return ok
refused:
  return err
end
