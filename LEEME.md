# Queens Lab · Guía de trabajo

El repositorio agrupa resultados que se pueden comprobar por separado. [El índice](SEQUENCES.md) permite entrar por secuencia y [la portada](README.md) por pregunta matemática. Los documentos técnicos están en inglés para facilitar la revisión externa.

## La constante de las n reinas

[El programa en C++](results/simkin-alpha/README.md) acepta una tolerancia y permite comprobar un testigo guardado. Los extremos calculados comparten 129 cifras significativas por truncamiento. Lean cubre un algoritmo exhaustivo y varios resultados condicionales. Falta certificar formalmente el paso del testigo al valor de la constante.

## Reinas pacíficas en tableros impares

El [resultado para impares](results/odd-queens/README.md) aporta una construcción simultánea para todo lado impar $n\ge5\cdot10^{28}$. Lean comprueba que las dos cuotas satisfacen la hipótesis de la proposición 5.1 de Davies. La fórmula exacta y la cota de dos para el excedente usan esa proposición en papel. El paquete permite incorporar las pruebas geométricas pendientes y separa los tamaños restantes.

## Anchura típica de las soluciones de n reinas

En cada intervalo de filas se ajustan dos reglas afines módulo n+1, una por paridad de la fila. Si elegimos una solución ordinaria al azar con probabilidad uniforme, el número mínimo de intervalos dividido por n converge en probabilidad a **1/4 para n par y 4/11 para n impar**. Esto vale simultáneamente en las ocho orientaciones. El menor contraejemplo a la conjetura 3.4 de Mikhailovskii tiene orden 11.

[Artículo](results/width/width.pdf) · [Comprobaciones](results/width/README.md) · [Certificado Lean para 11](results/width/lean/README.md) · [Contribuciones y alcance](results/width/CONTRIBUTIONS.md)

## Dos trabajos complementarios

[Versiones publicadas en Hexagon, fuentes y comprobaciones](docs/papers.md) · [Alcance de Lean](lean/pair-review.md)

* [Cobertura con cinco y seis reinas](https://hexagonmath.org/2612.11675v1). En el tablero de lado 17 hay diez empates adicionales con cinco reinas. En el de lado 21 seis reinas cubren 347 casillas de 16 maneras. Se determinan los umbrales exactos para los tres primeros niveles de puntuación.
* [Información por filas y columnas](https://hexagonmath.org/2612.11677v1). El trabajo estima cuántos pares de patrones hacen falta para representar una fracción fija de las soluciones. Se aplica también a permutaciones, a ciertas familias de cuadrados latinos y al tablero toroidal bajo hipótesis explícitas. La cota se refiere a listas de patrones.

## Resultado principal

[Umbrales lineales para la cobertura máxima](results/thresholds/thresholds.pdf) · [Demostración en Lean](lean/README.md) · [Archivos y comprobaciones](docs/hexagon.md)

El teorema 1 determina el orden de crecimiento de ambos umbrales incluso si se tolera un déficit entero de $t$ casillas. La cota inferior mejora al mover una reina a una fila ocupada, conservando su columna. La prueba en Lean incluye el crecimiento de cada columna fija de A376732. El criterio entre paridades, la primera reina aislada y los valores concretos de los umbrales se justifican por separado, fuera de Lean. La comprobación humana de la correspondencia entre enunciados sigue pendiente.

## Qué merece una primera lectura

1. **[La excepción de lado 21](results/six-queens/README.md).** Basta comprobar 441 casillas para ver que seis reinas cubren 347. Contar todas las configuraciones óptimas exige una prueba adicional.
2. **[Los marcos](results/frames/README.md).** Orientar el tablero hacia el borde más lejano extiende el argumento de [cuatro y cinco reinas](results/coverage/README.md) al interior. La demostración establece que los dos umbrales mínimos crecen linealmente con k. A partir del primero toda colocación de máxima cobertura es independiente. A partir del segundo el conjunto de óptimos permanece idéntico al añadir una corona de casillas, pasando de lado n a lado n+2.
3. **[Los cuatro umbrales](results/thresholds/README.md) y [la demostración completa](results/thresholds/thresholds.pdf).** Con cuatro reinas, una misma colocación gana en todos los tableros de lado 11 en adelante. El conjunto de ganadoras se estabiliza por paridad desde el 15. La nota incluye la primera aparición de una reina aislada, el criterio para conservar las mismas coordenadas y los certificados de dos a cuatro reinas.
4. **[Casillas disponibles](results/vacancies/README.md).** Desde el lado 24, el mínimo para seis reinas se alcanza 32 veces. Una casilla más es imposible. Con dos más hay 84 colocaciones en lado par y 80 en lado impar. Estas frecuencias cubren una parte diminuta de la distribución.
5. **[La auditoría de A348129](results/placements/README.md).** La fila de lado 11 tiene un segundo contraste completo. El archivo candidato termina ahí. En las cuatro filas siguientes quedan 18 valores pendientes de otra comprobación individual.

## Qué queda abierto

Para calcular $Q(k+1,n)$ a partir de $Q(k,n)$ basta saber la media de casillas libres en una colocación uniforme. Para añadir dos reinas de una vez hay que descontar los pares de casillas libres que se atacan. Dos ejemplos de lado 4 muestran por qué conservar solo el número de casillas libres de cada colocación pierde información. Sigue abierta la posibilidad de calcular la corrección agregada sin recorrer las colocaciones.

## Cómo continuar

Al retomar una línea, indicar el repositorio, la carpeta del resultado, la revisión de Git y el primer punto sin validar. Si una prueba afecta a varias secuencias, actualizar un solo documento y enlazarlo desde el índice. Las [reglas de trabajo](docs/workflow.md) incluyen una plantilla breve.

Se pueden repetir las comprobaciones con `python3 tools/check.py`. La opción `--full` repite las búsquedas de profundidad fija y requiere un compilador C++17. Las verificaciones no equivalen a revisión humana. Véase [el registro de contribuciones](CONTRIBUTIONS.md).
