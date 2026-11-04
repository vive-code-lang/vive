	.text
	.file	"structs.c"
	.globaltype	__stack_pointer, i32
	.functype	take8 (i64) -> (i64)
	.functype	take16 (i32) -> (i64)
	.functype	take24 (i32) -> (i64)
	.functype	take64 (i32) -> (i64)
	.functype	take64_cptr (i32) -> (i64)
	.functype	make16 (i32, i64) -> ()
	.functype	make24 (i32, i64) -> ()
	.functype	call_twice (i64) -> (i64)
	.functype	opaque64 (i32) -> (i64)
	.section	.text.take8,"",@
	.hidden	take8                           # -- Begin function take8
	.globl	take8
	.type	take8,@function
take8:                                  # @take8
	.functype	take8 (i64) -> (i64)
# %bb.0:
	local.get	0
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.take16,"",@
	.hidden	take16                          # -- Begin function take16
	.globl	take16
	.type	take16,@function
take16:                                 # @take16
	.functype	take16 (i32) -> (i64)
# %bb.0:
	local.get	0
	i64.load	8
	local.get	0
	i64.load	0
	i64.add 
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.take24,"",@
	.hidden	take24                          # -- Begin function take24
	.globl	take24
	.type	take24,@function
take24:                                 # @take24
	.functype	take24 (i32) -> (i64)
# %bb.0:
	local.get	0
	i64.load	16
	local.get	0
	i64.load	0
	i64.add 
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.take64,"",@
	.hidden	take64                          # -- Begin function take64
	.globl	take64
	.type	take64,@function
take64:                                 # @take64
	.functype	take64 (i32) -> (i64)
# %bb.0:
	local.get	0
	i64.load	56
	local.get	0
	i64.load	0
	i64.add 
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.take64_cptr,"",@
	.hidden	take64_cptr                     # -- Begin function take64_cptr
	.globl	take64_cptr
	.type	take64_cptr,@function
take64_cptr:                            # @take64_cptr
	.functype	take64_cptr (i32) -> (i64)
# %bb.0:
	local.get	0
	i64.load	56
	local.get	0
	i64.load	0
	i64.add 
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.make16,"",@
	.hidden	make16                          # -- Begin function make16
	.globl	make16
	.type	make16,@function
make16:                                 # @make16
	.functype	make16 (i32, i64) -> ()
# %bb.0:
	local.get	0
	local.get	1
	i64.store	0
	local.get	0
	local.get	1
	i64.const	1
	i64.add 
	i64.store	8
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.make24,"",@
	.hidden	make24                          # -- Begin function make24
	.globl	make24
	.type	make24,@function
make24:                                 # @make24
	.functype	make24 (i32, i64) -> ()
# %bb.0:
	local.get	0
	local.get	1
	i64.store	0
	local.get	0
	local.get	1
	i64.const	2
	i64.add 
	i64.store	16
	local.get	0
	local.get	1
	i64.const	1
	i64.add 
	i64.store	8
                                        # fallthrough-return
	end_function
                                        # -- End function
	.section	.text.call_twice,"",@
	.hidden	call_twice                      # -- Begin function call_twice
	.globl	call_twice
	.type	call_twice,@function
call_twice:                             # @call_twice
	.functype	call_twice (i64) -> (i64)
	.local  	i32, i32, i64, i32, i64, i32, i64, i32, i64, i32, i64, i32, i64, i32, i64
# %bb.0:
	global.get	__stack_pointer
	i32.const	192
	i32.sub 
	local.tee	1
	global.set	__stack_pointer
	local.get	1
	i32.const	128
	i32.add 
	i32.const	56
	i32.add 
	local.tee	2
	local.get	0
	i64.const	7
	i64.add 
	local.tee	3
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	48
	i32.add 
	local.tee	4
	local.get	0
	i64.const	6
	i64.add 
	local.tee	5
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	40
	i32.add 
	local.tee	6
	local.get	0
	i64.const	5
	i64.add 
	local.tee	7
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	32
	i32.add 
	local.tee	8
	local.get	0
	i64.const	4
	i64.add 
	local.tee	9
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	24
	i32.add 
	local.tee	10
	local.get	0
	i64.const	3
	i64.add 
	local.tee	11
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	16
	i32.add 
	local.tee	12
	local.get	0
	i64.const	2
	i64.add 
	local.tee	13
	i64.store	0
	local.get	1
	i32.const	128
	i32.add 
	i32.const	8
	i32.add 
	local.tee	14
	local.get	0
	i64.const	1
	i64.add 
	local.tee	15
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	8
	i32.add 
	local.get	15
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	16
	i32.add 
	local.get	13
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	24
	i32.add 
	local.get	11
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	32
	i32.add 
	local.get	9
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	40
	i32.add 
	local.get	7
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	48
	i32.add 
	local.get	5
	i64.store	0
	local.get	1
	i32.const	64
	i32.add 
	i32.const	56
	i32.add 
	local.get	3
	i64.store	0
	local.get	1
	local.get	0
	i64.store	128
	local.get	1
	local.get	0
	i64.store	64
	local.get	1
	i32.const	64
	i32.add 
	call	opaque64
	local.set	0
	local.get	1
	i32.const	56
	i32.add 
	local.get	2
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	48
	i32.add 
	local.get	4
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	40
	i32.add 
	local.get	6
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	32
	i32.add 
	local.get	8
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	24
	i32.add 
	local.get	10
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	16
	i32.add 
	local.get	12
	i64.load	0
	i64.store	0
	local.get	1
	i32.const	8
	i32.add 
	local.get	14
	i64.load	0
	i64.store	0
	local.get	1
	local.get	1
	i64.load	128
	i64.store	0
	local.get	1
	call	opaque64
	local.set	3
	local.get	1
	i32.const	192
	i32.add 
	global.set	__stack_pointer
	local.get	3
	local.get	0
	i64.add 
                                        # fallthrough-return
	end_function
                                        # -- End function
	.ident	"clang version 18.1.8"
	.section	.custom_section.producers,"",@
	.int8	1
	.int8	12
	.ascii	"processed-by"
	.int8	1
	.int8	5
	.ascii	"clang"
	.int8	6
	.ascii	"18.1.8"
	.section	.text.call_twice,"",@
	.section	.custom_section.target_features,"",@
	.int8	2
	.int8	43
	.int8	15
	.ascii	"mutable-globals"
	.int8	43
	.int8	8
	.ascii	"sign-ext"
	.section	.text.call_twice,"",@
