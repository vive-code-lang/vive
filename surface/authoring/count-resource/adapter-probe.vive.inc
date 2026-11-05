# Direct raw-leaf probes appended inside the declaring provider module.
# No selected Source domain guards; expose status and payload independently.
proc close_probe in tag?:word payload?:word zero?:word ok tag payload zero err -
  locals handle:word
  call raw_open handle payload else open_error
  drop payload
  call raw_close handle payload else close_error
  set tag 0
  jump done
close_error:
  set tag 2
  jump done
open_error:
  set tag 4
done:
  set zero 0
  return ok
end

proc fake_close in payload?:word ok payload err -
  locals handle:word
  set handle 1
  call raw_close handle payload -> done done
done:
  return ok
end
