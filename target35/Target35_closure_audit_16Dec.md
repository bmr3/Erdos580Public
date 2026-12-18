# Target35 — cierre de dependencias y auditoría de corrección
16 de diciembre de 2026

## Alcance y estado

Si un grafo simple de orden n tiene al menos ceil(n/2) vértices de grado al menos ceil(n/2), contiene todo árbol de orden floor(n/2), para 1 ≤ n ≤ 35. Se toma Target27 como resultado previo. Se congela el rango y se mantienen los comprobadores existentes.

**Cierre numérico acumulado: 0 identidades sin evidencia.** El nuevo cierre realmente ejecutado es el de las premisas condicionadas seleccionadas; la unión exacta incluye resultados de ejecuciones anteriores preservadas en el paquete. No se afirma una nueva reproducción limpia de todos los generadores históricos desde los archivos originales, ni una certificación formal del código. Esa condición más fuerte del documento de congelación no se ha cumplido. No se presenta como una prueba incondicional ya certificada.

## Ejecución y procedencia

Paquete congelado: Target35_integrated_replay_audit_15Dec(1).zip. SHA-256 e915de54a4bca084aad20b3c37fcfd9528504d11a3a4e4584e870482f3c67038.
Se recuperaron sus cuatro suplementos y las cuatro extracciones originales de Target29, 31, 33 y 35. Python 3.12.16, NetworkX 3.6.1, GCC 14.2.0, x86_64. Compilación de los motores C existentes con -O3 -shared -fPIC -fsanitize=undefined -fno-sanitize-recover=undefined; aserciones activas.

| Comprobación | Resultado |
|---|---:|
| Trabajos presentes al inicio | 14.805 |
| Premisas presentes al inicio | 66.589 |
| Trabajos restantes realmente ejecutados | 29.339 |
| Premisas restantes realmente ejecutadas | 159.272 |
| Trabajos totales | 44.144 |
| Premisas distintas totales | 225.861 |
| Pendientes en el checkpoint final | 0 |

Comandos, relativos al directorio que contiene work/:

    export PYTHONHASHSEED=0
    unset PYTHONOPTIMIZE
    FLAGS="-O3 -shared -fPIC -fsanitize=undefined -fno-sanitize-recover=undefined"
    gcc $FLAGS work/base/audit/one_dp.c -o work/base/audit/one_dp.so
    gcc $FLAGS work/base/audit/two_checked.c -o work/base/audit/two_checked.so
    gcc $FLAGS -Iwork/base/audit work/src/two_dp_cache_checked.c -o work/out/two_dp_cache_checked.so
    export TARGET35_CACHE_LIB="$PWD/work/out/two_dp_cache_checked.so"
    cp Target35_conditioned_checkpoint.jsonl work/out/fresh_selected.jsonl
    python -u work/src/replay_selected_final.py work/base work/hypergraphs work/out/fresh_selected.jsonl
    python work/src/replay_selected_final.py work/base work/hypergraphs work/out/fresh_selected.jsonl --check

Ejecución: COMPLETE, código 0. Comprobación: TOTAL 44144 225861 DONE 44144 225861, código 0. Cada registro inicial se preservó; la comparación por (índice,c,aristas fijas,modo) y lista exacta de densidades con el final histórico coincidió. SHA-256 del checkpoint nuevo: 790f9660cf09008a68c548288787925aac73988377c0553aa505921f9b0bc309.

Se regeneró la selección de 1.911 ramas auxiliares k=16, incluidas 489 que ya pertenecían a perfiles. Los dos archivos de dependencias y trabajos coincidieron byte a byte con los archivados: 1.675 trabajos, 8.496 premisas. El comprobador de cotas auxiliares k=15 regeneró las cotas de las 89 ramas con 870 ocurrencias de premisas y margen entero mínimo 1.

La comprobación de unión, Target35_final_identity_check_16Dec.py, terminó con código 0. No es un motor de búsqueda: verifica conjuntos de identidades, ausencia de solapamientos indebidos, unión de familias y enlace a las premisas aceptadas. Su entrada es la extracción congelada, el checkpoint completado y los dos archivos de selección k=16 regenerados.

También se repitieron las 194 plantillas mínimas k=15 y la auditoría estricta Burnside de aristas borradas. Posteriormente se constató que el paquete congelado ya preservaba ejecuciones aceptadas de estas fases; la repetición no aporta nuevas exclusiones y no se cuenta como progreso único.

## Cobertura exacta

| k | Árboles residuales | Pares | Ramas | Perfiles |
|---:|---:|---:|---:|---:|
| 14 | 117 | 1,016 | 12,192 | 4,752 |
| 15 | 488 | 3,965 | 51,545 | 20,582 |
| 16 | 1,634 | 16,124 | 225,736 | 93,181 |
| 17 | 5,344 | 61,467 | 922,005 | 387,687 |
| Total | 7,583 | 82,572 | 1,211,478 | 506,202 |

674,548 exclusiones elementales: 610,798 por Kopylov y 63,750 por núcleo camino sobre el ciclo. Otras 30,728 ramas no son perfiles. Las 41 alternativas k=14, 375 plantillas y 89 auxiliares k=15, 734 plantillas y 1,422 auxiliares adicionales k=16, y las familias k=17 se enlazan sin duplicidad. En k=17: 16,793 bloques clique, 1,588 estabilidad, 3,538 una arista, 5,893 conflictos de color, 153 hipergrafos, 83 triples y 19 particiones. Las 489 ramas geométricas k=16 se cuentan en perfiles, no dos veces.

Dos defectos de cobertura aparente quedan resueltos por identidad:
* La repetición del motor histórico de ciclos k=16 tenía 13,641 positivos frente a 92,692 históricos. Los otros 79,051 están cubiertos por los positivos de los comprobadores de perfil de la continuación. La inclusión de los 92,692 positivos en los 93,181 perfiles se verificó exactamente. Para k=15, los 20,582 positivos históricos coinciden con su repetición y están en perfiles.
* Los 1,545 identificadores efectivamente repetidos de estabilidad histórica y los 43 del suplemento son disjuntos y su unión coincide con las 1,588 ramas asignadas. La palabra historical_only en el suplemento distingue procedencia, no indica que falte la repetición histórica.

Los índices de árbol de entrada y salida preservan el layout por índice, incluida closed_round5.csv y resolved_full.csv en k=17; mismo índice y árbol en todos los comprobadores.

## Corrección de las inferencias y de los programas existentes

### Reducciones e inventario

La normalización de mínimo número de aristas fuerza exactamente k vértices L de grado k en orden 2k, y S independiente de grado menor que k. Si hubiera k+1 vértices altos, toda arista necesitaría perder dos altos al borrarla, forzando K_(k+1), que contiene el árbol. En orden impar 2k+1 se elimina un vértice, sobreviven al menos k altos de grado al menos k. Los árboles menores se prolongan con hojas. Con H=G[L], m=e(H), E=e(L,S), E=k²−2m. Las hojas de padres altos se añaden mientras falten vértices.

Por Erdős–Sós y la igualdad de Riordan–Scott, m≥2k+1: la igualdad en la cota de G exigiría regularidad k−2. Si F es el núcleo de orden f, H no contiene F. La igualdad 2m=k(f−2), tras excluir núcleo estrella, fuerza cliques K_(f−1), al menos dos. Por promedio, s de S alcanza r+2≥f vecinos. El componente menos intersectado deja disponibles ≥d(s)/2 fuera. Se coloca F menos una hoja que tiene ≤r/2 hojas originales en la clique, la hoja del núcleo en s y sus hojas originales fuera de la clique; las otras se restauran en L. Así 2m<k(f−2).

El peeling rectangular cuenta cada arista al eliminar su primer extremo hasta que falta capacidad de una de las partes. La mejora de una hoja distingue núcleo mínimo ausente (peeling) o superviviente: los vértices de la parte del padre tienen grado original exactamente a−1, o se restaura la hoja. La cota se obtiene maximizando el recuento sobre el tamaño residual. En la cota de padre excepcional, todo vecino bueno de la imagen de su vecino en F−w permitiría restaurar w y sus hojas; se derivan el número máximo de buenos y sus grados. Para múltiples padres, un grado bueno a+t permite añadir todas las hojas de padres en S antes de restaurar las de padres altos. La cota de grado S usa H+s y Erdős–Sós: en igualdad d(s)>f−2 contradice regularidad.

tree_coverage.cpp verifica representatividad inductiva desde el singleton adjuntando una hoja a cada vértice de cada representante. La codificación ordenada de hijos caracteriza isomorfismo enraizado, y el mínimo sobre centros el isomorfismo no enraizado; se rechazan duplicados. screening_check.py regenera conjuntos exactos (layout,m). Se verificaron las hipótesis del resultado de Piguet–Stein para diámetro ≤5 y Bazgan–Li–Woźniak para caminos con hojas en un único vértice. La existencia del ciclo resulta de m≥2k+1; cada bloque de b>c≥4 satisface Kopylov; c=3 solo permite aristas y triángulos por orejas. El presupuesto suma b−1≤k−1 y se completa con sumandos no negativos. Si F es camino y f≤c cabe en el ciclo.

### Geometría y motores de perfil

Cada vértice exterior evita vecinos consecutivos de C. Dos exteriores adyacentes no pueden tener vecinos distintos a distancia 1 o 2 (sustituir el arco corto por camino exterior aumenta el ciclo). geometry.py enumera máscaras independientes y posiciones compatibles; una corrida lineal de longitud l tiene independencia máxima ceil(l/2). Sumar compatibilidades de pares es una cota superior, no una afirmación de realizabilidad simultánea. Cuerdas prohibidas por caminos hamiltonianos se comprueban por conectividad y grados del camino obtenido tras eliminar aristas del ciclo. Las tablas se construyen maximizando x para cada y,z permitido, incluyendo cotas inducidas de Erdős–Sós. Los encabezados correspondientes se compararon con las tablas regeneradas.

En one_dp.c, two_checked.c, two_dp_cache_checked.c, perfiles C++ de fases 4–6,8 y exactos de work15, una máscara prohibida procede de incrustar el núcleo tras eliminar uno o dos vértices independientes. Las posiciones retenidas son inyectivas y usan aristas del ciclo más aristas fijas; las hojas de padres omitidos ocupan posiciones altas no usadas y disjuntas. Las componentes camino se colocan sobre segmentos consecutivos del ciclo. Omitir posibles testigos solo debilita el rechazo. Una pareja exige dos vecinos bajos distintos. La clausura ascendente por bits enumera superconjuntos por inducción. Rotación y reflexión solo si preservan la base; con aristas fijas se enumeran todas las submáscaras exteriores activas, y se permutan solo exteriores aislados.

En compresión no condicionada, un par exterior se clasifica por cardinalidades e intersección. Si el distinguido tiene n posiciones exteriores y la segunda máscara tiene i dentro y j fuera, un par requerido con tamaños a,b e intersección h cabe si a≤n, b≤i+j, h≤i, a+b−h≤n+j; se reserva primero el común y luego las dos partes disjuntas. Valida la propagación de perfiles.

Con x,y,z las tres clases de aristas, X=kc−2x−y, Y=k(k−c)−2z−y. La enumeración de triples necesarios incluye toda configuración real. El distinguido de grado máximo d cumple kd≥E y los demás tienen grado ≤d. La envolvente superior es necesaria por convexidad y los productos cruzados son enteros. El DP de t sumandos e igualdad de una suma maximiza la otra: por inducción, ningún perfil real excede el máximo. La caché hereda cotas no limitadas por d: aumentar la máscara distinguida solo prohíbe más vecinos candidatos; tomar mínimos de cotas válidas es seguro. El representante de exteriores aislados con bits mínimos no es mayor y se asigna primero. No se usa rotación firmada histórica defectuosa en los motores de la nueva ejecución ni en las variantes C++ revisadas; se utilizan tipos sin signo. Las máscaras son de ≤17 bits, los campos combinados caben en 64 bits, DP cubre sumas hasta 17² y se comprueban límites de objetivos. UBSan no sustituye la prueba de corrección.

### Auxiliares, particiones, hipergrafos

Los representantes de aristas son (0,d), (0,c), (c,c+1), transportables por simetría de la base; una clase de cuerdas tiene c elementos o c/2 si es diametral. Se regeneró la máxima selección que evita pares incompatibles k=15,k=16. Cada grupo de conflictos aporta a lo sumo una arista; cada omitida debe tener exclusión válida. Los caps restantes acotan por arriba clases de aristas. La partición exterior usa camino más largo p y máximo n vecinos en C: p−1≤z≤floor(|R|(p−1)/2) por Erdős–Gallai, n≤y≤|R|n; se enumera posición del máximo hasta reversión o fuera del camino y vecindades independientes hasta simetría. En partición de cuerdas, x≥xmin implica vértice de al menos ceil(2(xmin−c)/c) cuerdas; se enumeran todos los subconjuntos hasta reflexión. special_partitions/select.py exige igualdad de subcasos requeridos y usados, valida testigos y registra caps completos. El cap x≤55 de árbol 38002 se obtiene independientemente del teorema de packing con check_packing12.py: completar un complemento de menos de diez aristas a diez solo elimina aristas del host; el certificado verifica los isomorfismos y testigos de la familia de exactamente diez.

Los hipergrafos mantienen aristas elegidas A y disponibles P. Ramas de inclusión y exclusión de e∈P cubren todas las completaciones. Solo se eliminan candidatos cuya unión con aristas seleccionadas contiene conjunto prohibido. Una terna con una elegida o cuádrupla con dos elegidas vuelve incompatibles las dos restantes. Grupos de conflictos acotan cardinalidad o suma de categorías, contando arista común dos veces al acotar suma de grados. round5_check_sym fija vértice de grado de cuerda máximo y ordena exteriores por grado de corte; prefijos mínimos de cotas dan nuevas cotas válidas. Los testigos h verifican mapa alto, aristas y omitidos independientes sin marca. Los conjuntos de vecinos bajos comunes tienen tamaño ≥k menos la suma de grados altos internos correspondientes; límites ordenados b_i≥i permiten elegir distintos representantes.

Para lastsmall y≥4: si y≤3, H[R] tiene ≥12 aristas, contiene B de seis vértices por ex(7,B)=11 comprobado exhaustivamente. Borrar dos vértices del ciclo para cubrir todos menos quizá un extremo alto de corte deja ocho vértices con ≥19 aristas, también contiene B por Erdős–Sós. Las raíces intercambiables permiten elegir grados ≤9 y ≤7, suma ≤16<17, existe vecino bajo común para centro sin marca. La extensión de hojas completa T.

Los certificados round4, round5, triples y sweep solo aceptan bifurcaciones exhaustivas y terminales por estas cotas o testigos positivos de núcleo/ciclo comprobados. replay_old_clauses_fast.py enlaza cláusulas heredadas a los testigos positivos o las premisas condicionadas. Los 153 árboles de refutación, 1,113,661 nodos, 53 grupos de testigos y 42,587 representantes producen 1,600,086 cláusulas expandidas en la etapa histórica independiente. Las 9,957 premisas heredadas distintas están incluidas en las 225,861 completadas. No se confía en un SAT negativo ni se acepta un timeout.

### Plantillas y estabilidad

El bosque bloque-corte cubre todas las configuraciones mediante uniones disjuntas e identificaciones de un vértice; el bloque i necesita m−suma de caps de los otros. Se enumeran raíces y adjunciones. Isomorfismos transportan todas las futuras adjunciones; WL solo sirve de cubeta. Debajo de umbral se usa clique completa o cierre no hamiltoniano de Bondy–Chvátal para b=c+1: en el complemento máximo grado b−3 y cada arista con suma de grados extremos ≥b−1. closure_templates.py enumera las realizaciones permitidas, no solo una realización codiciosa.

Sobre el umbral se aplican los resultados de Füredi–Kostochka–Luo–Verstraëte; orden 16 usa sobrecubierta de clique unida a bosque de estrellas. En k=17 el refinamiento depende de Caso 3.1 de Füredi–Kostochka–Verstraëte. Un núcleo bipartito t,t+2 pierde ≤t−4 aristas y tiene camino exterior a1-x-y-a2. Si hay arista b1b2 en la otra parte, elegir t de ella y añadir dos universales opuestos da bipartito equilibrado denso. Corolario 2.10 produce ciclo hamiltoniano a través de los dos caminos que pasan por ambos universales. Sustituirlos por b1b2 y por a1-x-y-a2 da ciclo de longitud 2t+2, imposible. Las restricciones del caso impiden las demás aristas de B. Por tanto, para ese caso, B es independiente. Con j vértices de las estrellas exteriores, e≤binom(t,2)+t(b−t−j)+3j−2; G4 solo q=10 tiene cap 3+3(b−3)+floor((b−3)/2). Las 53 obligaciones grandes comprenden 36 impares encima, 16 pares encima que exceden ambos caps y una debajo. En las 16 se usan H y G2; en G2 se prueban tamaños de B, distinguidos y adjuntos. El razonamiento exige la aplicación precisa del teorema fuente.

Para todo subgrafo exacto se enumeran repartos de borrado entre bloques. Los representantes deben provenir de permutaciones que fijan articulaciones y preservan plantilla. Las clases iniciales de gemelos son automorfismos por transposición; refinarlas por vecindades de borrado preserva también el conjunto previo. Por inducción, una arista por par de clases cubre todos los borrados. El código verifica clase y permutación. El producto cubre todos los bloques y comprueba exactamente m aristas. Para dos cliques K8 unidas en una raíz, Burnside y unicidad enraizada comprueban cobertura de clases de 0 a 8 borrados: 1,2,5,14,37,98,252,585,1239.

Los motores positivos verifican todo mapa aunque venga de caché: inyectividad, aristas, omitidos independientes sin marca y Hall. Un ciclo se verifica por vértices distintos y aristas consecutivas. Si se usa supergrafo J, el testigo persiste en subgrafos que conservan sus aristas requeridas: borrados ajenos solo disminuyen grados internos y mejoran Hall. Un contraejemplo debe borrar una arista requerida; se recurre por cada una, memo solo después de todos los hijos válidos. Un límite de búsqueda produce fallo/defer, nunca exclusión positiva. Esto justifica replay_clique, replay_general_templates, replay_exact_cached, replay_refined, replay_last3 y programas históricos dense/odd_stability/stability_cached/stability_product, bajo cobertura de plantillas.

## Referencias revisadas

Riordan y Scott, A short proof of the Erdős–Sós conjecture, arXiv:2609.15893v3, teorema 2 (igualdad), https://people.maths.ox.ac.uk/scott/Papers/erdossos.pdf.
Piguet y Stein, arXiv:0712.3382, teorema 2.
Bazgan, Li y Woźniak, J. Graph Theory 34 (2000) 269–276, corolario 9.
Füredi, Kostochka, Luo y Verstraëte, arXiv:1704.02866, teoremas 2.2, 2.3', lema 3.2.
Füredi, Kostochka y Verstraëte, arXiv:1507.05338, corolario 2.10 y caso 3.1.

## Condición de aceptación aún no cumplida

Toda rama tiene una fuente positiva, todas las premisas seleccionadas han quedado enlazadas a una ejecución completa y se documentan las razones de corrección de las familias de comprobadores. No se reinterpretan los resultados históricos como nuevos.

Para cumplir literalmente la regla de publicación fijada el 15 de diciembre resta una reproducción end-to-end limpia que regenere todas las familias históricas necesarias (no solo replay_integrated.sh audit ni fresh-selected-and-hypergraphs), con sus entradas fijadas y estados fail-closed. La comprobación de identidad no prueba por sí misma que un registro positivo histórico proceda de una ejecución correcta; la garantía depende de la procedencia de esas ejecuciones y de la revisión del código. No se ha ejecutado ese procedimiento global completo en esta sesión. Tampoco hay certificación formal del código ni revisión externa de Target35. El manuscrito actualizado mantiene esa distinción. Sin modificaciones a GitHub ni ejecución de Lean.
