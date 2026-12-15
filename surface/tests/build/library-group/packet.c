#include "vive.h"

int main(void) {
    struct vive_make_result made = vive_make(-17);
    if (!made.ok) return 1;
    vv_obj_Packet packet = made.out_packet;
    struct vive_sample_result read = vive_sample(&packet, 0);
    return !(read.ok && read.out_value == -17);
}
