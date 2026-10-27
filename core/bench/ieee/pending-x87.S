/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
.att_syntax prefix
.text
.globl vv_test_arm_x87
.type vv_test_arm_x87,@function
vv_test_arm_x87:
    fninit
    fldz
    fldz
    fdivp %st, %st(1)
    fstp %st(0)
    movw $0x037e,-2(%rsp)
    fldcw -2(%rsp)
    ret
.size vv_test_arm_x87,.-vv_test_arm_x87

/* Read both control and status without synchronizing a pending exception. */
.globl vv_test_x87_state
.type vv_test_x87_state,@function
vv_test_x87_state:
    fnstcw -2(%rsp)
    fnstsw %ax
    movzwl %ax,%edx
    movzwl -2(%rsp),%eax
    shl $16,%eax
    or %edx,%eax
    ret
.size vv_test_x87_state,.-vv_test_x87_state

.globl vv_test_clear_x87
.type vv_test_clear_x87,@function
vv_test_clear_x87:
    fninit
    ret
.size vv_test_clear_x87,.-vv_test_clear_x87
.section .note.GNU-stack,"",@progbits
