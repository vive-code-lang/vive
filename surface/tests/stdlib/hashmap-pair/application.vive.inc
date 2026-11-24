// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The two provider prototypes stay private to this test client.
sum Yield { Ok(Key,Value), Err(Empty) }
drain_next(edit drain:Drain)->Yield = map_drain_next[word,word];
into_next(edit iter:MapInto)->Yield = map_into_next[word,word];

pub domain Mode = 0..3;
pub domain Order = 0..1;

pub sum Report {
  Complete(Count,Count,Count),
  InitRefused,
  Unexpected
}

// Each bit certifies its whole pair. Reject unrecognized and repeated pairs.
pair_bit(key:Key,value:Value,v8:Value,v16:Value,v21:Value)->Count {
  if key==8 && value==v8 { return 1; }
  if key==16 && value==v16 { return 2; }
  if key==21 && value==v21 { return 4; }
  return 0;
}

observe(seen:Count,key:Key,value:Value,v8:Value,v16:Value,v21:Value)->Count {
  bit:=pair_bit(key,value,v8,v16,v21);
  if bit==0 || (seen & bit)!=0 { return 0; }
  return seen+bit;
}

drain_history(take map:Map,early:Bool,v8:Value,v16:Value,v21:Value)->Report {
  match drain(map) {
    Err(restored) => {
      gone:=release(restored);
      return Unexpected();
    }
    Ok(cursor) => {
      seen:Count:=0;
      match drain_next(cursor) {
        Err(_) => { gone:=release_drain(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_drain(cursor); return Unexpected(); }
        }
      }
      match drain_len(cursor) {
        Err(_) => { gone:=release_drain(cursor); return Unexpected(); }
        Ok(left) => { if left!=2 { gone:=release_drain(cursor); return Unexpected(); } }
      }
      if early {
        gone:=release_drain(cursor);
        return Complete(1,2,1);
      }
      match drain_next(cursor) {
        Err(_) => { gone:=release_drain(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_drain(cursor); return Unexpected(); }
        }
      }
      match drain_next(cursor) {
        Err(_) => { gone:=release_drain(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_drain(cursor); return Unexpected(); }
        }
      }
      match drain_next(cursor) {
        Err(_) => {}
        Ok(_,_) => { gone:=release_drain(cursor); return Unexpected(); }
      }
      match drain_next(cursor) {
        Err(_) => {}
        Ok(_,_) => { gone:=release_drain(cursor); return Unexpected(); }
      }
      match drain_len(cursor) {
        Err(_) => { gone:=release_drain(cursor); return Unexpected(); }
        Ok(left) => { if left!=0 { gone:=release_drain(cursor); return Unexpected(); } }
      }
      match drain_finish_empty(cursor) {
        Err(restored) => { gone:=release_drain(restored); return Unexpected(); }
        Ok(empty) => {
          match release(empty) {
            Err(_) => { return Unexpected(); }
            Ok(_) => { return Complete(3,0,seen); }
          }
        }
      }
    }
  }
}

into_history(take map:Map,early:Bool,v8:Value,v16:Value,v21:Value)->Report {
  match into_iter(map) {
    Err(restored) => {
      gone:=release(restored);
      return Unexpected();
    }
    Ok(cursor) => {
      seen:Count:=0;
      match into_next(cursor) {
        Err(_) => { gone:=release_into(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_into(cursor); return Unexpected(); }
        }
      }
      match into_len(cursor) {
        Err(_) => { gone:=release_into(cursor); return Unexpected(); }
        Ok(left) => { if left!=2 { gone:=release_into(cursor); return Unexpected(); } }
      }
      if early {
        gone:=release_into(cursor);
        return Complete(1,2,1);
      }
      match into_next(cursor) {
        Err(_) => { gone:=release_into(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_into(cursor); return Unexpected(); }
        }
      }
      match into_next(cursor) {
        Err(_) => { gone:=release_into(cursor); return Unexpected(); }
        Ok(key,value) => {
          seen=observe(seen,key,value,v8,v16,v21);
          if seen==0 { gone:=release_into(cursor); return Unexpected(); }
        }
      }
      match into_next(cursor) {
        Err(_) => {}
        Ok(_,_) => { gone:=release_into(cursor); return Unexpected(); }
      }
      match into_next(cursor) {
        Err(_) => {}
        Ok(_,_) => { gone:=release_into(cursor); return Unexpected(); }
      }
      match into_len(cursor) {
        Err(_) => { gone:=release_into(cursor); return Unexpected(); }
        Ok(left) => { if left!=0 { gone:=release_into(cursor); return Unexpected(); } }
      }
      match release_into(cursor) {
        Err(_) => { return Unexpected(); }
        Ok(_) => { return Complete(3,0,seen); }
      }
    }
  }
}

pub run(mode:Mode,v8:Value,v16:Value,v21:Value,order:Order)->Report {
  a:Key:=16;
  b:Key:=21;
  c:Key:=8;
  av:Value:=v16;
  bv:Value:=v21;
  cv:Value:=v8;
  if order==1 {
    a=21;
    b=8;
    c=16;
    av=v21;
    bv=v8;
    cv=v16;
  }
  match init(4) {
    Err(_) => { return InitRefused(); }
    Ok(map) => {
      match insert(map,a,av) {
        Err(_) => { gone:=release(map); return Unexpected(); }
        Ok(inserted) => { if inserted!=1 { gone:=release(map); return Unexpected(); } }
      }
      match insert(map,b,bv) {
        Err(_) => { gone:=release(map); return Unexpected(); }
        Ok(inserted) => { if inserted!=1 { gone:=release(map); return Unexpected(); } }
      }
      match insert(map,c,cv) {
        Err(_) => { gone:=release(map); return Unexpected(); }
        Ok(inserted) => { if inserted!=1 { gone:=release(map); return Unexpected(); } }
      }
      if mode==0 { return drain_history(map,false,v8,v16,v21); }
      if mode==1 { return into_history(map,false,v8,v16,v21); }
      if mode==2 { return drain_history(map,true,v8,v16,v21); }
      return into_history(map,true,v8,v16,v21);
    }
  }
}
