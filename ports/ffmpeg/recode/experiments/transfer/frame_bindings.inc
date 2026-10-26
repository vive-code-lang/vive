# The fixture uses the released RecodePicture type. FFmpeg allocates three
# auditable plane buffers and releases the shell.
private foreign trusted nounwind proc fixture_make c ht_make in id:word f?:word ok = f err =
private foreign trusted nounwind proc fixture_release c ht_release in f:word result?:word ok result err -
proc fixture_picture in id:word picture?:RecodePicture ok id picture err id
  locals f:word
  call fixture_make id f ?
  pack picture f
  return ok
end
proc fixture_inspect_retire in picture:RecodePicture result?:word ok result err -
  locals f:word
  unpack picture f
  call fixture_release f result ?
  return ok
end
proc fixture_cancel in picture:RecodePicture ok - err -
  locals result:word
  call fixture_inspect_retire picture result ?
  return ok
end

# Test-only, one concrete frame type. Claims are one-shot and are bound to
# these two workers by the test host. The client receives an opaque endpoint.
resource TxFixture h:word
resource RxFixture h:word
private foreign trusted nounwind proc f_tx c ht_claim_tx in h?:word ok h err -
private foreign trusted nounwind proc f_rx c ht_claim_rx in h?:word ok h err -
private foreign trusted nounwind proc f_put c ht_put in h:word f:word wait:word ok = err =
private foreign trusted nounwind proc f_get c ht_get in h:word f?:word ok h f err h
private foreign trusted nounwind proc f_close c ht_close in h:word ok - err -
private foreign trusted nounwind proc f_cancel c ht_cancel in h:word f?:word ok f err -
proc claim_tx in tx?:TxFixture ok tx err -
  locals h:word
  call f_tx h ?
  pack tx h
  return ok
end
proc claim_rx in rx?:RxFixture ok rx err -
  locals h:word
  call f_rx h ?
  pack rx h
  return ok
end
proc send_t in tx:TxFixture p:RecodePicture wait:word ok tx wait err tx p wait
  locals h:word f:word
  unpack tx h
  unpack p f
  call f_put h f wait else retained
  pack tx h
  return ok
retained: pack p f
  pack tx h
  return err
end
proc receive_t in rx:RxFixture p?:RecodePicture ok rx p err rx
  locals h:word f:word
  unpack rx h
  call f_get h f else held
  pack p f
  pack rx h
  return ok
held: pack rx h
  return err
end
proc close_t in tx:TxFixture ok - err -
  locals h:word
  unpack tx h
  call f_close h ?
  return ok
end
proc cancel_rx in rx:RxFixture p?:RecodePicture ok p err -
  locals h:word f:word
  unpack rx h
  call f_cancel h f ?
  pack p f
  return ok
end
