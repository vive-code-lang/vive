pub fn compare<F>([split,packed,mode,denied]:[u64;4], raw:&[u8], operation:F) -> (usize,Option<Vec<u8>>)
where F: FnOnce(&str,&str,u64,u64) -> Vec<u8> {
    let mut attempts=0;
    let mut own=|input:&[u8]| {
        let text=std::str::from_utf8(input).ok()?;
        if !text.is_empty() {
            let index=attempts; attempts+=1;
            if index==denied as usize {return None;}
        }
        Some(text.to_owned())
    };
    let split=split as usize;
    let Some(input)=raw.get(..split) else {return (attempts,None)};
    let Some(text)=own(input) else {return (attempts,None)};
    let other;
    let pattern=if mode&3<2 {
        let Some(value)=own(&raw[split..]) else {return (attempts,None)};
        other=value;
        &other
    } else {&text};
    let range=|shift:u32|((packed>>shift)&65535) as usize;
    let Some(view)=text.get(range(0)..range(16)) else {return (attempts,None)};
    let Some(needle)=pattern.get(range(32)..range(48)) else {return (attempts,None)};
    (attempts,Some(operation(view,needle,mode,packed)))
}
