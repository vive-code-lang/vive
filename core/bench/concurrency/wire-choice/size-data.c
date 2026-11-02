/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vive_core.h"
bool vv_owned_channel_new(uint64_t *);
bool vv_owned_channel_send(uint64_t, vv_buffer, uint64_t);
bool vv_owned_channel_receive(uint64_t, vv_buffer *, uint64_t);
bool vv_owned_channel_end_send(uint64_t);
bool vv_owned_channel_end_receive(uint64_t);

int main(void) {
    uint64_t id, word = 713;
    vv_buffer sent = {&word, 1, 1}, received;
    if (!vv_owned_channel_new(&id)) return 1;
    if (!vv_owned_channel_send(id, sent, 0)) return 2;
    if (!vv_owned_channel_receive(id, &received, 0)) return 3;
    if (!vv_owned_channel_end_send(id) || !vv_owned_channel_end_receive(id)) return 4;
    return !(received.data == &word && received.len == 1 && received.cap == 1);
}
