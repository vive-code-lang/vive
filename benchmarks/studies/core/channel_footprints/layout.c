#include "owned_channel.c"
#include <stdio.h>
int main(void) {
    printf("%zu\t%zu\t%zu\n", sizeof(buffer_channel), offsetof(buffer_channel, message),
           sizeof(((buffer_channel *)0)->message));
}
