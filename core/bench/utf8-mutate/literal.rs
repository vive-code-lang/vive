mod text_cases;

fn edges([split,packed,mode,denied]:[u64;4],raw:&[u8])->(usize,Option<Vec<u8>>) {
    let mut attempts=0;
    let mut own=|input:&[u8]| {
        let text=std::str::from_utf8(input).ok()?;
        if !text.is_empty() {
            let index=attempts;attempts+=1;
            if index==denied as usize {return None;}
        }
        Some(text.to_owned())
    };
    let split=split as usize;
    let Some(input)=raw.get(..split) else {return (attempts,None)};
    let Some(text)=own(input) else {return (attempts,None)};
    let other;
    let pattern=if mode<2 {
        let Some(value)=own(&raw[split..]) else {return (attempts,None)};
        other=value;
        &other
    } else {&text};
    let range=|shift:u32|((packed>>shift)&65535) as usize;
    let Some(view)=text.get(range(0)..range(16)) else {return (attempts,None)};
    let Some(needle)=pattern.get(range(32)..range(48)) else {return (attempts,None)};
    let start=view.starts_with(needle);
    let end=view.ends_with(needle);
    let stripped=if mode&1==0 {view.strip_prefix(needle)} else {view.strip_suffix(needle)};
    let bytes=stripped.unwrap_or("").as_bytes();
    let mut frame=Vec::new();
    for field in [u64::from(stripped.is_none()),u64::from(start),u64::from(end),mode&1,
                  packed,bytes.len() as u64,mode,0] {
        frame.extend_from_slice(&field.to_le_bytes());
    }
    frame.extend_from_slice(bytes);
    (attempts,Some(frame))
}
fn main() {
    text_cases::run(edges);
}
