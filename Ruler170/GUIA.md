# Qué vale el límite de las reglas restringidas

El resultado local es una **serie exacta con una cota de error previa al cálculo**. Hay dos demostraciones en Lean que llegan a la respuesta pedida por Google DeepMind. La construcción esencial y una primera fórmula exacta ya estaban en el trabajo anónimo [v2dery](https://erdosproblemaday.com/submission/v2dery). La revisión local ha conseguido comprobar la cadena que el revisor del sitio dejó abierta. No se ha enviado nada.

## El valor, en cinco pasos

Para $N\geq0$, $F(N)$ es el mínimo número de marcas en $\{0,\ldots,N\}$ que realizan todas las diferencias de $0$ a $N$. El límite pedido es

$$
\boxed{c=\lim_{N\to\infty}\frac{F(N)}{\sqrt N}
=2+\sum_{j=0}^{\infty}\frac{\delta_j}{2^{j+1}}}.
$$

Para hallar un término basta operar con enteros.

1. Para el índice $n$ toma $t=48\cdot2^n$, $m=t^3$ y $k=m-2t+1$.
2. Considera todos los vectores $a=(a_0,\ldots,a_{m-1})$ de enteros no negativos con suma $t^4$. Cada coordenada indica una cantidad. No hay que encontrar reglas.
3. Para cada vector calcula las sumas $C_d(a)=\sum_{i=0}^{m-1-d}a_i a_{i+d}$ para $0\le d\le k$. Conserva la menor y llama $B_t$ a la mayor de esas cantidades entre todos los vectores. La suma no es cíclica. La composición constante $a_i=t$ garantiza $B_t>0$.
4. Escribe $H(t)=\min(3t,\lfloor\sqrt{\lfloor t^7/B_t\rfloor}\rfloor)$ y $u_n=\lfloor(H(t)+24)/48\rfloor$. La raíz se toma en enteros. La [fórmula (2)](manuscript/rulers.pdf#page=1) sustituye incluso los extremos y la raíz por productos, sumas y cocientes enteros.
5. Define $\delta_j=u_{j+1}-2u_j$. Siempre es $-1,0$ o $1$. Tras $n$ términos el valor parcial es exactamente $u_n/2^n$. El error es a lo sumo $5/(8\cdot2^n)$, también para $n=0$.

Por tanto, para un error absoluto menor que $2^{-n}$ basta obtener **un** entero $u_n$. La enumeración propuesta es descomunal. Ya en el primer paso $m=110\,592$. El teorema es de computabilidad y precisión garantizada. Nadie necesita hacer esa enumeración para verificar la demostración.

Como comprobación, $u_0=2$, $u_1=3$ y $u_2=6$. Los dos primeros dígitos son $-1,0$. Las aproximaciones $2,3/2,3/2$ pueden repetirse. Los dígitos tienen signo y el error decrece según la cota aun si dos sumas parciales coinciden. El [lema de los primeros términos](Ruler170/Beginning.lean#L113) los fuerza mediante desigualdades.

## Por qué funciona

**El puente al problema.** En Lean, restar naturales trunca los resultados negativos a cero. Para una diferencia estrictamente positiva eso obliga a usar el par en el orden correcto. La diferencia cero exige que haya alguna marca y se realiza repitiéndola. El intervalo completo acredita que el mínimo existe. En longitud cero sólo sirve $\{0\}$, así que $F(0)=1$. La división real de Lean asigna cero al cociente con denominador cero. El término inicial no altera el límite. [`Erdos170.minimum_eq`](Ruler170/Identification.lean) identifica los dos mínimos para **todo** $N$.

**De muchas longitudes a todas.** Una regla fija de longitud $s\ge1$ y $a$ marcas permite construir, para todo $N$ suficientemente grande, otra con cociente a lo sumo $(a+7)/\sqrt{s}$. Se combinan sus marcas con una base de diferencias cíclicas y se cubre entera la banda que falta al final. Primero se fija $s$ y después se hace crecer $N$. El ínfimo de esas cotas identifica el límite porque la propia definición da una cota inferior con pérdida $7/\sqrt N$. Esto cierra el cuantificador que faltaría si sólo se tuviera una subsucesión. Véanse las [pp. 5–7](manuscript/rulers.pdf#page=5).

**La medida intermedia.** Se busca una medida positiva $\mu$ en $[0,1]$ cuya autocorrelación $\mu*\widetilde\mu$ domine la longitud en $[-1,1]$. Es una desigualdad en todos los conjuntos borelianos. Admite átomos. Una regla produce tal medida al repartir cada marca en una celda y reparar los extremos. Se deduce $\inf \mu(\mathbb R)\le c$. Para la desigualdad contraria hay que construir reglas a partir de la medida.

El anónimo elige sitios al azar y retiene muchos pares disjuntos para cada diferencia buena. Una proyección sobre un cuerpo finito asigna a cada sitio un conjunto único de etiquetas, compartido por todas las diferencias. Los acarreos se coordinan al convertir las etiquetas en marcas enteras. Una reparación final cubre las bandas completas que aún faltan. Esto produce reglas de coste tan próximo a la masa como se quiera, en longitudes arbitrariamente grandes. Como ya hay convergencia para todas las longitudes, $c$ no puede superar ninguna masa admisible. La [p. 3](manuscript/rulers.pdf#page=3) pone juntas las dos desigualdades. La existencia de una medida óptima se demuestra además en 4.36.

**De las medidas a los dígitos.** El paso decisivo cuantifica el error de usar una rejilla finita. Escribe $Z_t=B_t/t^5$. Para todo entero $t\ge2$,

$$
\frac{1-1/t}{\sqrt{(1+1/t)Z_t}}
\le c\le \frac{1}{\sqrt{Z_t}}+2\sqrt{\frac{2t-1}{t^3}} .
$$

De aquí se obtiene $H(t)-6\le tc\le H(t)+4$. El redondeo desplazado da $|u_n-2^nc|\le5/8$. Al restar dos errores sucesivos con sus factores, $|\delta_n|\le15/8<2$. La serie se cancela término a término hasta $u_n/2^n$, pues $u_0=2$. Véanse las [pp. 4–5](manuscript/rulers.pdf#page=4).

## Qué comprueba la segunda demostración

En las [pp. 14–17](manuscript/rulers.pdf#page=14) se conservan las posiciones de las marcas durante la construcción. Cada medida admisible se obtiene como límite débil de reglas de todas las longitudes, con peso $1/\sqrt N$ por marca normalizada. También se prueba la necesidad. Una medida de masa mínima equivale a una forma límite alcanzable con exceso de marcas $o(\sqrt N)$. Queda abierta aquí la cuestión distinta de si cada forma óptima se alcanza con mínimos finitos exactos.

El otro cambio es una inyección de diferencias con signo en ventanas de marcas. Da para cada regla $A$ de longitud $N$ y cada $t\ge2$,

$$
B_t\,|A|^2\ \ge\ t^5(t-1)^3
\left\lfloor\frac{N}{t^3-t}\right\rfloor.
$$

Al tomar múltiplos de $t^3-t$ se recupera directamente la mitad inferior de la desigualdad de rejilla. La recuperación de medidas y el recubrimiento por celdas bastan para la otra mitad. [`Erdos170.direct_formula`](profiles/DirectFormula.lean) prueba la fórmula sin depender de la respuesta definida antes, del teorema original de convergencia ni del teorema de transferencia de coste. Se comparten construcciones combinatorias, las definiciones y resultados de base. [`Erdos170.alternative`](profiles/DirectFormula.lean) identifica la respuesta por definición para dar el tipo oficial.

## Tres cantidades distintas

| Magnitud | Qué se ha demostrado |
|---|---|
| $c$ | La serie anterior da el valor exacto pedido. En 4.36 se obtiene además un [umbral efectivo para la propia sucesión](native/Rate.lean). Ese algoritmo auxiliar sí usa valores finitos de $F$ para buscar una semilla. Los dígitos no los usan. |
| $1/c^2$ | Es la suma de la serie factorial de v2dery. El control de sus coeficientes es $S_t-4/t\le1/c^2\le S_t+3/t$. Para $t\ge64$ el error al usar $1/\sqrt{S_t}$ para $c$ es a lo sumo $144/t$. [Proposición 8.1](manuscript/rulers.pdf#page=12). |
| $c^2$ | Un testigo de 256 celdas da $c^2\le100026821798281/40960000000000<2.4421$. La cota parcial de [Martini](https://erdosproblemaday.com/submission/9yx3u8) es más fina. Su veredicto no acredita esta solución. |

El [suplemento sobre la longitud máxima](DUAL.md) comprueba otra interpretación de $1/c^2$. Para $k$ marcas sea $L(k)$ la mayor longitud posible. En el extremo se agota el presupuesto, porque añadir la marca inmediata al extremo derecho alarga la regla en una unidad. Así $F(L(k))=k$, sin suponer monotonía de $F$, y $L(k)/k^2$ tiende a $1/c^2$. Las listas de segmentos de Google admiten ceros. Se demuestra que sólo en el óptimo se necesita identificar las posiciones con marcas distintas. La identidad de Wichmann $m^2+m-2-3N=(2r-s+1)^2$ y la cota estricta de arriba excluyen a toda la familia y sus reflejos del mínimo para $N$ grande. El dictamen mencionaba esa consecuencia. Hay una [refutación formal previa](https://github.com/lefttosolve2/open-math-agents/pull/142221).

En la versión libre se permiten marcas en cualquier parte de $\mathbb Z$. Su mínimo $D(n)$ satisface $D(n)\le F(n)$. El testigo refuta también que el límite libre de $D(n)^2/n$ pueda superar $2.4421$. No determina el valor exacto libre.

En [Yang y Liao, p. 1243](https://www.sciengine.com/doi/pdf/C09935577A044270AB80F1A050CE95D7#page=7), la primera inferencia controvertida es pasar de la igualdad de autocorrelaciones (4.3) a la mezcla (4.4). Las [pp. 19–22](manuscript/rulers.pdf#page=19) dan un contraejemplo que procede de reglas reales, excluyen un factor positivo y comprueban las lecturas con raíces de Fourier. Para raíces principales cabe incluso cambiar las fases de las tres frecuencias. Se pudo leer el texto chino indexado. Algunos signos tipográficos son dudosos. La contradicción con el teorema 1.3 procede directamente del testigo entero, con independencia de esa lectura.

El intervalo $1.5602939647<c<1.5610178217$ se ha contrastado aparte mediante la prueba analítica del [apéndice A](manuscript/rulers.pdf#page=24), enteros, racionales y bolas de Arb. Se leyó el código Sage y se hicieron comprobaciones independientes en Python. No se ejecutó Sage. Estas cifras quedan fuera de Lean y se pueden retirar sin alterar la respuesta ni el testigo.

## Dónde buscar un error

1. **El tipo.** Comparar [el original](upstream/170.lean.txt) con [la solución generada](evidence/436/170.lean.txt) y las [cuatro mutaciones](evidence/436/compare.log). Cambiar el soporte, quitar la distancia final, elevar al cuadrado el valor o limitarse a longitudes pares hace fallar cada comparación.
2. **La transferencia.** Revisar las colisiones en una fila, el posible colapso de una recta en la proyección, el acarreo al plegar una coordenada y la banda final. En la prueba reforzada importan las etiquetas que se reponen y el paso de tests positivos a su complemento. Hay un segundo recuento en papel en la p. 10.
3. **La verificación.** La [matriz](EVIDENCIAS.md) señala las declaraciones y los controles. Ejecutar `python3 -B verify_receipts.py` dentro de la carpeta. Es una inspección de evidencias. Para comprobar los términos de prueba hay que seguir la [reconstrucción completa](REPRODUCE.md), incluido `ExactConstant`. La repetición por el núcleo y la comprobación de la exportación por Nanoda cubren riesgos distintos. Ninguna sustituye a la revisión humana de qué afirman los tipos.
4. **El criterio editorial.** La respuesta especifica un real computable con error previo. No se afirma que exista una forma elemental o un algoritmo rápido. Hay [trabajo concurrente con otra serie](https://github.com/lefttosolve2/open-math-agents/pull/275340). Se declara la procedencia en [el registro](PROVENANCE.md).

El manuscrito y el [borrador en inglés](SUBMISSION-DRAFT.md) han sido redactados con Codex, GPT-6. La [guía del sitio](https://erdosproblemaday.com/guide) pide que el participante redacte su exposición y explique qué comprobó personalmente. Falta esa revisión y redacción humana. Cualquier envío, publicación o contacto requiere una decisión posterior sobre la versión concreta y su destino. El sitio decide el veredicto.
