choose:
  lt n m -> adopt transfer
adopt:
  call heap_adopt_order<T> base tail n -> adopted adopt
adopted:
  set pos n
  set n m
  set m pos
