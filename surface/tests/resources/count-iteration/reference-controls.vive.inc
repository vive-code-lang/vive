# Independent raw-leaf adapter probes, appended in the declaring module.

proc retry in a?:word b?:word c?:word d?:word ok a b c d err -
  locals handle:word data:word
  call raw_open handle data else refused
  drop data
  call raw_read handle a -> second second
second:
  call raw_read handle b -> third third
third:
  call raw_read handle c -> fourth fourth
fourth:
  call raw_read handle d -> final final
final:
  call raw_close handle data -> done done
done:
  drop data
  return ok
refused:
  drop data
  return err
end

proc seventh in out?:word ok out err -
  locals handle:word data:word
  call raw_open handle data else refused
  drop data
  call raw_read handle data -> next_0 next_0
next_0:
  drop data
  call raw_read handle data -> next_1 next_1
next_1:
  drop data
  call raw_read handle data -> next_2 next_2
next_2:
  drop data
  call raw_read handle data -> next_3 next_3
next_3:
  drop data
  call raw_read handle data -> next_4 next_4
next_4:
  drop data
  call raw_read handle data -> next_5 next_5
next_5:
  drop data
  call raw_read handle data -> next_6 next_6
next_6:
  drop data
  call raw_close handle data -> done done
done:
  drop data
  set out 99
  return ok
refused:
  drop data
  return err
end

proc fake_handle in out?:word ok out err -
  locals handle:word
  set handle 1
  call raw_read handle out -> done done
done:
  drop handle
  return ok
end
