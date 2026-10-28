private proc create_item in id:word item?:word ok = item err =
  locals tag:word
  and tag id 3
  shl item id 3
  add item item tag
  return ok
end

private proc read_tag in item:ref<word> tag?:word ok = tag err =
  ref.word tag item
  and tag tag 7
  return ok
end

private proc revise in item:word mode:word tag:word ok = err =
  xor item item 1
  and tag item 7
  return ok
end

private proc dispose_item in item:word ok - err -
  drop item
  return ok
end

private proc fold_item in item:word h:word ok h err h
  locals id:word tag:word
  shr id item 3
  and tag item 7
  mul h h 33
  add h h id
  mul h h 33
  add h h tag
  drop item
  return ok
end
