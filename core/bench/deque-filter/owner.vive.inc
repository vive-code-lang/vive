resource Resident id:word payload:owner

private proc create_item in id:word item?:Resident ok = item err =
  locals box:owner tag:word tail:word identity:word
  set identity id
  and tag id 3
  xor tail tag 90
  owner.from box tag tail else refused
  pack item identity box
  return ok
refused:
  return err
end

private proc read_tag in item:ref<Resident> tag?:word ok = tag err =
  locals box:ref<owner>
  ref.field box item payload
  ref.load tag box 0 else failed
  drop box
  return ok
failed:
  drop box
  return err
end

private proc revise in item:Resident mode:word tag:word ok = err =
  locals id:word box:owner replacement:owner tail:word
  unpack item id box
  xor tag tag 1
  xor tail tag 90
  eq mode 2 -> replace edit
edit:
  owner.store box 0 tag else restore
  owner.store box 1 tail else restore
  pack item id box
  return ok
replace:
  owner.from replacement tag tail else restore
  drop box
  pack item id replacement
  return ok
restore:
  pack item id box
  return err
end

private proc dispose_item in item:Resident ok - err -
  locals id:word box:owner
  unpack item id box
  drop box
  return ok
end

private proc fold_item in item:Resident h:word ok h err h
  locals id:word box:owner tag:word
  unpack item id box
  owner.load tag box 0 else failed
  mul h h 33
  add h h id
  mul h h 33
  add h h tag
  drop box
  return ok
failed:
  drop box
  return err
end
