
# Authored scalar-only public signature: both ordinary exits offer one word.
# The body returns success; declarations still carry its complete exit shape.
proc scalar_probe in value:word result?:word ok value result err value result
  set result value
  return ok
end
