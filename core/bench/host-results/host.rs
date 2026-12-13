include!(concat!(env!("VIVE_RESULT_DIR"), "/vive_frame_value.rs"));
include!(concat!(env!("VIVE_RESULT_DIR"), "/vive_named_value.rs"));

fn main() {
    let mut dst = [0];
    let frame = vive_frame_value::call(&[], &mut dst, 17, 2, 8, 7);
    assert!(frame.ok && !frame.refused);
    assert_eq!((frame.out_pcm, frame.out_consumed, dst[0]), (0x1_0000_0001, 0x2_0000_0009, 17));
    for rate in [0, 1] {
        let result = vive_frame_value::call(&[], &mut dst, 31, rate, 8, 7);
        assert!(!result.ok);
        assert_eq!(result.refused, rate == 0);
        assert_eq!(result.out_pcm, if rate == 0 { 0x1_0000_0001 } else { 0 });
        assert_eq!((result.out_consumed, dst[0]), (0, 31));
    }
    let named = vive_named_value::call();
    assert_eq!((named.ok, named.out_switch, named.out1, named.out_field_name), (true, 3, 5, 7));
}
