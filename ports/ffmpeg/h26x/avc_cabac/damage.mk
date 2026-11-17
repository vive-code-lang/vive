avc_damage_source := $(dir $(lastword $(MAKEFILE_LIST)))damage_probe.c
avc-damage-client: $(avc_damage_source) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(avc_damage_source)" -o avc-damage-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) avc-damage-client.o $(FF_EXTRALIBS))
