xevd_control_source := $(dir $(lastword $(MAKEFILE_LIST)))control.c

xevd-control: $(xevd_control_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(xevd_control_source)" -o xevd-control.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) xevd-control.o $(FF_EXTRALIBS))
