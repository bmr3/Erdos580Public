# Target35 — certificación computacional integral (16 diciembre 2026)

## Resultado
**PASS, código 0.** Certificación computacional integral por etapas, reanudable, de la extensión de la formulación en vértices de Erdős #580 hasta n=35, sobre la base previamente comprobada hasta n=27. No se afirma una formalización en Lean ni una revisión externa. Las inferencias matemáticas y el análisis de corrección del código están en el manuscrito y el documento Target35_closure_audit_16Dec.md (su estado de reproducción quedó actualizado por el presente documento).

El procedimiento final `final_clean_16Dec/finalize_integral.sh` ejecutó todos sus controles, incluidas la comparación de las identidades de cada trabajo positivo, la unión de perfiles, el inventario residual, los verificadores de auxiliares, estabilidad, particiones, hipergrafos y premisas, y el verificador de unión de identidades. El archivo `logs/finalize_integral.exit` contiene 0 y `logs/final_identity_gate.exit` contiene 0. El resultado real es:

    COMPLETE: all necessary selected computation families accepted; exact global branch join passed.
    PASS all 1211478 branch identities; selected fresh premises 225953 missing 0

## Cobertura y procedencia

| k | Pares residuales | Ramas | Perfiles | Faltantes |
|---:|---:|---:|---:|---:|
|14|1016|12192|4752|0|
|15|3965|51545|20582|0|
|16|16124|225736|93181|0|
|17|61467|922005|387687|0|
|Total|82572|1211478|506202|0|

Los 674.548 descartes elementales son 610.798 por Kopylov y 63.750 por núcleo camino. Los perfiles suman 506.202 y las otras familias 30.728. Se verificó el inventario de 78.849 árboles en los cuatro órdenes nuevos, por inducción desde el singleton; las 486.374 extensiones de una hoja corresponden a los órdenes 14–17.

La ejecución fresca de los hipergrafos seleccionó **10.049 premisas heredadas distintas**, 92 más que el inventario anterior de 9.957. Se preservaron las 225.861 premisas anteriormente aceptadas por identidad exacta y se ejecutaron los 44 trabajos agrupados que faltaban, con 104 premisas (92 nuevas y 12 previamente aceptadas). La unión completa de trabajos es 44.176, premisas distintas 225.953; no hay faltantes. El verificador seleccionado devolvió literalmente:

    TOTAL 44176 225953 DONE 44176 225953

| Familia | Resultado comprobado |
|---|---|
|Alternativas k=14|41 (28 cortas, 3 cuerda y 10 barridos); barrido fresco 239 refutaciones|
|k=15 auxiliares|89 ramas, 179 trabajos, 870 ocurrencias, slack mínimo 1|
|k=15 plantillas|194 trabajos mínimos, 369 ramas, 6 cortas, cobertura de borrados Burnside|
|k=16 auxiliares|1.911 ramas, 1.675 trabajos, 8.496 premisas; 489 solapan con perfiles|
|k=16 plantillas|734 = 699 clique + 25 general + 10 exacta|
|k=17 clique|16.793 ramas|
|k=17 estabilidad|1.545 históricas rehechas en 30/30 batches más 43 suplementarias rehechas|
|k=17 una arista|3.538 ramas|
|k=17 conflictos|5.893 ramas|
|k=17 hipergrafos|153 certificados, 1.113.661 nodos; 53 grupos de testigos, 42.587 representantes, 1.600.086 cláusulas expandidas|
|k=17 triples|83 ramas asignadas, 51 certificados, 22.103 nodos, 18.182 representantes, 491.909 cláusulas|
|k=17 particiones|19 ramas, 70 trabajos, 130 premisas; 1.190 ocurrencias de testigos directos|
|k=17 perfiles adicionales|37 trabajos, 140 premisas|
|Perfiles históricos originales|13 familias de trabajos positivos, 64.547 trabajos reejecutados|
|Continuación exacta|1.137 + 13.513 + 17.521 premisas positivas (los tres dominios completos)|

Las cifras de distintas categorías no deben sumarse cuando hay solapamiento; el comprobador global exige pertenencia por identidad exacta y una asignación disjunta de ramas.

## Entradas, entorno y reproducción
- Archivo congelado `Target35_integrated_replay_audit_15Dec(1).zip`: SHA256 e915de54a4bca084aad20b3c37fcfd9528504d11a3a4e4584e870482f3c67038. Los cuatro ZIP anidados y sus manifiestos se comprobaron en la nueva extracción. Sus rutas y resultados figuran en los archivos `logs/*.sha256`.
- Python 3.12.16, NetworkX 3.6.1, GCC/G++ 14.2.0; `PYTHONHASHSEED=0`, aserciones activas (sin PYTHONOPTIMIZE). Los motores comprobados se recompilaron con `-O3 -shared -fPIC -fsanitize=undefined -fno-sanitize-recover=undefined`. Se instaló NetworkX en la nueva máquina.
- Checkpoint final: `Target35_conditioned_integral_16Dec.jsonl`. SHA256 4e6dbafc50f4091be91c28162fb88fc18a10e8c079d41b08c4c0909cf0c41a2a. Es igual a `final_clean_16Dec/fresh_selected.jsonl`. Los archivos de selección generados, registros positivos y recibos permiten comprobar la nueva dependencia por identidad.
- Los scripts de orquestación `run_family.sh`, `profile_work/run_profiles.sh`, `exact_work/run_exact.sh`, `finalize_integral.sh` y `Target35_integral_identity_check_16Dec.py` enlazan las etapas de cálculo existentes. Los motores de búsqueda no se ampliaron. El paquete de evidencia conserva los registros, selecciones, planes y scripts; el archivo congelado original contiene las fuentes y entradas grandes. No es un sustituto de ese archivo.
- Comprobación final, con el árbol limpio reconstruido como en la ejecución: `bash final_clean_16Dec/finalize_integral.sh`. El cierre real se ejecutó con recibos de las etapas previas y el checkpoint completado; **no es una ejecución monolítica de todos los cálculos desde cero**.
- Las 13 familias de perfiles repitieron los trabajos originales que aportan positivos, y las tres continuaciones cubrieron sus dominios completos. No se repitieron búsquedas sin contribución a la prueba. El envoltorio general de k=16 se detuvo tras comprobar las 25 identidades asignadas, al pasar a una variante histórica redundante; su salida 130 se conserva, pero el gate específico de las 25 retorna 0. La última continuación exacta se pausó y reanudó con cinco procesos conservando los positivos exactos; el último recibo es 0. Estos avisos no se contabilizan como exclusiones.
- Se corrigieron problemas de orquestación de rutas en la compilación y del nombre local select.py que sombreaba al módulo estándar (mediante Python -P), y el directorio de trabajo del replay de triples. Los reintentos necesarios terminaron correctamente; los logs de los primeros intentos se preservan.
- No hubo cambios en GitHub ni ejecuciones nuevas de Lean. No se trata de una nueva certificación por terceros.

## Alcance lógico y límite de confianza
Se usa el resultado hasta 27 previamente establecido. Para 2k=28,30,32,34, la normalización y las reducciones demostradas, junto con los teoremas externos citados, definen el universo residual verificado. Cada rama es descartada por una inferencia elemental o una familia de pruebas finitas aceptadas, con todas sus premisas de perfil enlazadas. La extensión a 29,31,33,35 sigue por borrado de un vértice, y los árboles menores por extensión con hojas. El resultado es una prueba asistida por computadora, no una prueba certificada por el kernel de Lean. Confía en la corrección de los comprobadores inspeccionados, las bibliotecas, compiladores e intérprete, hardware, teoremas citados y procedencia del checkpoint aceptado. Los comprobadores de unión por sí solos no demuestran la validez de una inferencia ni sustituyen la inspección de su motor. La revisión de corrección se documentó en el cierre previo; este documento sustituye su antiguo estado pendiente de reproducción, no sus razonamientos. La ayuda de IA debe declararse y el autor debe revisar las afirmaciones antes de enviar a terceros.
