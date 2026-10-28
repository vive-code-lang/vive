
private proc make_data in n:word data?:buffer<word> ok = data err =
  locals x:word
  buffer.init data 1 ?
  set x n
  buffer.put data x else bad
  return ok
bad:
  drop data
  return err
end

private proc finish in slot:slice<word> done:Settled@slot ok slot err slot
  locals ready:Ready@slot seen:word
  call recycle slot done ready else retired
  call close_ready slot ready seen -> retired retired
retired:
  return ok
end

# Both source descriptors are empty siblings. Both workers carry the same generation.
proc pair in gen:word first_in:word second_in:word first?:word second?:word ok = first second err =
  locals home:buffer<word> a:slice<word> b:slice<word> first_data:buffer<word> second_data:buffer<word> ar:Ready@a br:Ready@b aq:Pending<Submitted>@a bq:Pending<Submitted>@b both:Pending<Both>@a after:Pending<AfterAck>@a aa:Receipt<Ack>@a ae:Receipt<Target>@a be:Receipt<Target>@b ad:Settled@a bd:Settled@b n1:word er1:word n2:word er2:word
  buffer.init home 0 ?
  slice.open a home 0 0 else no_a
  slice.open b home 0 0 else no_b
  call make_data first_in first_data else no_first
  call make_data second_in second_data else no_second
issue_a:
  call issue a gen ar else issue_a
issue_b:
  call issue b gen br else issue_b
start_a:
  call submit a ar first_data aq else start_a
start_b:
  call submit b br second_data bq else start_b
cancel_a:
  call cancel a aq both else cancel_a
ack_a:
  call observe<Ack> a gen aa else ack_a
  call ack_first a both aa after else ack_a
target_b:
  call observe<Target> b gen be else target_b
  call target_alone b bq be second_data n2 er2 bd else target_b
  call finish b bd -> read_b read_b
read_b:
  buffer.take second_data second else read_b
  drop second_data
target_a:
  call observe<Target> a gen ae else target_a
  call target_after_ack a after ae first_data n1 er1 ad else target_a
  call finish a ad -> read_a read_a
read_a:
  buffer.take first_data first else read_a
  drop first_data
  drop b
  drop a
  drop home
  return ok
no_second:
  drop first_data
no_first:
  drop b
no_b:
  drop a
no_a:
  drop home
  return err
end
